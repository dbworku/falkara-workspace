/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Lean.Term.Shape

import Lean.Meta.AppBuilder
import Lean.Meta.Match.MatcherApp.Basic
import Lean.Structure

/-!
# Pattern

The module defines the patterns by which the reading of an expression of Lean into a term of the
core takes a pair apart, the matches that it reads as such patterns or as choices between natural
numbers given by literals, the binders of a function that it reads, and the expression of Lean of a
value.
-/

public section

namespace Translator.Lean

open Falkara

/-- A pattern tree taking pairs apart, with leaves holding expressions, indices, or binder names. -/
inductive PairTree (α : Type) where
  /-- A leaf component that the pattern binds. -/
  | leaf (value : α)
  /-- A pair taken apart, with the names of its fields where its type names them. -/
  | pair (fields : Option (List (Lean.Name × String))) (first second : PairTree α)

/-- Splits the leaf of a pattern tree that holds an expression into a pair of two. -/
private def PairTree.split? (target first second : Lean.Expr)
    (fields : Option (List (Lean.Name × String))) : PairTree Lean.Expr → Option (PairTree Lean.Expr)
  | .leaf expression =>
    if expression == target then some (.pair fields (.leaf first) (.leaf second)) else none
  | .pair pairFields left right =>
    (left.split? target first second fields).map (.pair pairFields · right) |>.orElse fun _ ↦
      (right.split? target first second fields).map (.pair pairFields left ·)

/-- Maps every leaf of a pattern tree, or gives none where the map gives none for a leaf. -/
private def PairTree.mapOption {α β : Type} (f : α → Option β) : PairTree α → Option (PairTree β)
  | .leaf value => (f value).map .leaf
  | .pair fields first second => do
    return .pair fields (← first.mapOption f) (← second.mapOption f)

/-- Gives the leaves of a pattern tree, in order. -/
private def PairTree.leaves {α : Type} : PairTree α → List α
  | .leaf value => [value]
  | .pair _ first second => first.leaves ++ second.leaves

/-- Names the leaves of a pattern tree by the names at their indices. -/
def PairTree.named (names : Array Lean.Name) : PairTree Nat → PairTree Lean.Name
  | .leaf index => .leaf (names[index]?.getD .anonymous)
  | .pair fields first second => .pair fields (first.named names) (second.named names)

/-- Gives the pattern of the core that a pattern tree of binder names takes. -/
private def PairTree.toPattern (source : Lean.Expr) : PairTree Lean.Name → Lean.MetaM Core.Pattern
  | .leaf name =>
    if name.hasMacroScopes then refuse (.unnamedBinder source) else return .name name.toString
  | .pair fields first second =>
    return .pair (pairFieldsOf fields) (← first.toPattern source) (← second.toPattern source)

/-- Gives the term of every component that a pattern tree binds by its name, as the projection
of a whole. -/
def PairTree.componentsOf (whole : Core.Term) :
    PairTree Lean.Name → List (Lean.Name × Core.Term)
  | .leaf name => [(name, whole)]
  | .pair fields first second =>
    first.componentsOf (pairComponentOf fields whole true) ++
      second.componentsOf (pairComponentOf fields whole false)

/-- Reads the nested pair-destructuring pattern of a matcher body. -/
private def splitOf (rules : List Translation.Rule) (alternative : Lean.Expr) :
    Nat → PairTree Lean.Expr → Lean.Expr →
    Lean.MetaM (Option (PairTree Lean.Expr × Array Lean.Expr))
  | 0, _, _ => return none
  | fuel + 1, split, body => do
    if body.getAppFn == alternative then return some (split, body.getAppArgs)
    let .const (.str product "casesOn") _ := body.getAppFn | return none
    unless Translation.formerOf? rules product == some .product do return none
    let arguments := body.getAppArgs
    let (some minor, some major) := (arguments.back?, arguments.pop.back?) | return none
    let fields ← recordFieldsOf? rules (← shapeOf rules fuel major)
    Lean.Meta.lambdaBoundedTelescope minor 2 fun components inner ↦ do
      let #[first, second] := components | return none
      let some split := split.split? major first second fields | return none
      splitOf rules alternative fuel split inner

/-- Matches a single-alternative {lit}`match` taking a pair apart. -/
def matchPair? (rules : List Translation.Rule) (fuel : Nat) (expression : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × PairTree Nat × Nat × Lean.Expr)) := do
  let some matcher ← Lean.Meta.matchMatcherApp? expression | return none
  let (#[pair], #[alternative], #[{ numFields, numOverlaps := 0, hasUnitThunk := false }], #[]) :=
      (matcher.discrs, matcher.alts, matcher.altInfos, matcher.remaining)
    | return none
  if numFields < 2 then return none
  let information ← Lean.getConstInfo matcher.matcherName
  let some definition := information.value? | return none
  let body := (definition.instantiateLevelParams information.levelParams
    matcher.matcherLevels.toList).beta
      (matcher.params ++ #[matcher.motive] ++ matcher.discrs ++ matcher.alts)
  let some (split, arguments) ← splitOf rules alternative fuel (.leaf pair) body | return none
  unless arguments.size == numFields do return none
  let some leaves := split.mapOption (fun e ↦ arguments.findIdx? (· == e)) | return none
  let indices := leaves.leaves
  unless indices.length == numFields && (List.range numFields).all indices.contains do
    return none
  return some (pair, leaves, numFields, alternative)

/-- Rewrites a match on a natural number by literals and a wildcard into a chain of choices. -/
def matchLiterals? (rules : List Translation.Rule) (expression : Lean.Expr) :
    Lean.MetaM (Option Lean.Expr) := do
  let some matcher ← Lean.Meta.matchMatcherApp? expression | return none
  let (#[discriminant], #[]) := (matcher.discrs, matcher.remaining) | return none
  let some last := matcher.alts.back? | return none
  let literals := matcher.alts.toList.dropLast
  if literals.isEmpty then return none
  let .const natural _ := (← Lean.Meta.whnfR (← Lean.Meta.inferType discriminant)).getAppFn
    | return none
  unless Translation.formerOf? rules natural == some Core.Former.natural do return none
  let .lam _ _ motiveBody _ := matcher.motive | return none
  if motiveBody.hasLooseBVars then return none
  let some choice := rules.find? fun (rule : Translation.Rule) ↦
      rule.action == .primitive .booleanCond && rule.arity == 4 && rule.domain == .every
    | return none
  let information ← Lean.getConstInfo matcher.matcherName
  let type ← Lean.Meta.instantiateForall
    (information.type.instantiateLevelParams information.levelParams matcher.matcherLevels.toList)
    matcher.params
  let patterns : Option (List Lean.Expr) ← Lean.Meta.forallTelescope type fun binders _ ↦ do
    unless binders.size == 2 + matcher.alts.size do return none
    let some (Lean.Expr.fvar motive) := binders[0]? | return none
    let alternatives := binders.extract 2 (2 + matcher.alts.size)
    let types ← alternatives.mapM Lean.Meta.inferType
    let some lastType := types.back? | return none
    let literalTypes := types.toList.dropLast
    let .forallE _ _ (.app (.fvar head) (.bvar 0)) _ := lastType | return none
    unless head == motive do return none
    let found := literalTypes.filterMap fun
      | .forallE _ _ (.app (.fvar head) literal) _ =>
        if head == motive && !literal.hasFVar && !literal.hasLooseBVars && literal.nat?.isSome
        then some literal else none
      | _ => none
    return if found.length == literalTypes.length then some found else none
  let some patterns := patterns | return none
  let infos := matcher.altInfos.toList
  unless (infos.dropLast.all fun (info : Lean.Meta.Match.AltParamInfo) ↦
        info.hasUnitThunk && info.numFields == 0) &&
      (infos.getLast?.any fun (info : Lean.Meta.Match.AltParamInfo) ↦
        !info.hasUnitThunk && info.numFields == 1) do
    return none
  let binderName := match last with
    | .lam name _ _ _ => if name.hasMacroScopes || name.isAnonymous then `value else name
    | _ => `value
  let level ← Lean.Meta.getLevel motiveBody
  let chain := fun (number : Lean.Expr) ↦ do
    (patterns.zip literals).foldrM (init := (Lean.mkApp last number).headBeta)
        fun (literal, alternative) rest ↦ do
      let .lam _ _ body _ := alternative | refuse (.noTestExpression expression)
      if body.hasLooseBVar 0 then refuse (.noTestExpression expression)
      return Lean.mkApp4 (.const choice.constant [level]) motiveBody
        (← Lean.Meta.mkDecide (← Lean.Meta.mkEq number literal)) (body.lowerLooseBVars 1 1) rest
  if discriminant.isFVar then return some (← chain discriminant)
  Lean.Meta.withLetDecl ((← Lean.getLCtx).getUnusedName binderName)
      (← Lean.Meta.inferType discriminant) discriminant fun number ↦ do
    return some (← Lean.Meta.mkLetFVars #[number] (← chain number))

/-- A staged lambda binder before core binder elaboration. -/
structure PendingBinder where
  /-- The local variable of the binder. -/
  fvar : Lean.FVarId
  /-- The binder name as Lean gives it. -/
  name : Lean.Name
  /-- The type of the parameter. -/
  domain : Lean.Expr
  /-- Whether the body mentions the parameter. -/
  used : Bool
  /-- The pattern of an immediate pair destructuring. -/
  pair : Option (PairTree Lean.Name) := none

/-- Translates a staged binder into a core binder, resolving its type annotation on demand. -/
def toCoreBinder (context : TermContext) (alone : Bool) (source : Lean.Expr)
    (binder : PendingBinder) : Lean.MetaM Core.Binder := do
  if let some pattern := binder.pair then
    return ⟨← pattern.toPattern source, ← context.typeOf binder.domain⟩
  let isUnit := match binder.domain with
    | .const unit _ => Translation.formerOf? context.rules unit == some .unit
    | _ => false
  if alone && isUnit && !binder.used then return ⟨.unit, none⟩
  if binder.name.hasMacroScopes then refuse (.unnamedBinder source)
  return ⟨.name binder.name.toString, ← context.typeOf binder.domain⟩

/-- Gives an expression of a type that the reading reads as a value of the type, the value as Lean
writes it: a number by its numeral, after the negation where it is negative, a boolean by its
constructor, a character and a string by their literals, a pair and a list by their components, and
a structure by its constructor, or none where the value has no such expression, as a float, a
rational number that is no integer, or an array of bytes or of floats. -/
partial def expressionOf? (type : Lean.Expr) : Core.Value → OptionT Lean.MetaM Lean.Expr
  | .natural value | .integer _ (.ofNat value) => Lean.Meta.mkNumeral type value
  | .integer _ (.negSucc value) => do
    Lean.Meta.mkAppM ``Neg.neg #[← Lean.Meta.mkNumeral type (value + 1)]
  | .rational numerator 1 => expressionOf? type (.integer .integer numerator)
  | .float value => do
    guard (value.toBits == 0)
    Lean.Meta.mkNumeral type 0
  | .float32 bits => pure (Lean.mkApp (Lean.mkConst ``Float32.ofBits) (Lean.toExpr bits))
  | .typedArray .. => failure
  | .boolean value => pure (Lean.toExpr value)
  | .character value =>
    pure (Lean.mkApp (Lean.mkConst ``Char.ofNat) (Lean.mkRawNatLit value.toNat))
  | .string value => pure (Lean.mkStrLit value)
  | .pair first second => do
    let .app (.app (.const ``Prod _) firstType) secondType ← Lean.Meta.whnf type | failure
    Lean.Meta.mkAppM ``Prod.mk
      #[← expressionOf? firstType first, ← expressionOf? secondType second]
  | .array elements => do
    match ← Lean.Meta.whnf type with
    | .app (.const ``List _) elementType =>
      Lean.Meta.mkListLit elementType (← elements.mapM (expressionOf? elementType))
    | .app (.const ``Array _) elementType =>
      Lean.Meta.mkAppM ``List.toArray
        #[← Lean.Meta.mkListLit elementType (← elements.mapM (expressionOf? elementType))]
    | _ => failure
  | .structure _ fields => do
    let .const structureName levels ← Lean.Meta.whnf type | failure
    let environment ← Lean.getEnv
    guard (Lean.isStructure environment structureName)
    let constructor := Lean.getStructureCtor environment structureName
    let binders ← (Lean.Meta.forallTelescope
      (constructor.type.instantiateLevelParams constructor.levelParams levels) fun binders _ ↦
        binders.toList.mapM Lean.Meta.inferType : Lean.MetaM (List Lean.Expr))
    let values ← (binders.zip (fields.map (·.2))).mapM fun (fieldType, field) ↦
      expressionOf? fieldType field
    return Lean.mkAppN (Lean.mkConst constructor.name levels) values.toArray
  | _ => failure

end Translator.Lean
