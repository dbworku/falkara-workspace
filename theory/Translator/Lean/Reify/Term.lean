/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Lean.Meta.WHNF
public import Translator.Lean.Evaluate
public import Translator.Lean.Reify
public import Translator.Lean.Tree.Term

import Lean.Meta.Match.MatcherApp.Basic
import Translator.Lean.Reify.Declaration

/-!
# Term

The module defines the reading of a term of a theorem or a definition into its tree: a local by its
name, a natural number literal, an application of a local function, a function of parameters taken
at once, a value bound to a name, a match that takes a pair apart in one alternative, a match on a
natural number by literals, and an application of a constant with every argument, whether its binder
is explicit, what the environment tells of the constant where no rule of the translator holds there,
and the names of the fields of the pair that the application gives, takes apart, or maps, and the
type of a term as a target reads it.

## Implementation Notes

The type of a term is read as {name}`Translator.Lean.normalizedOf` gives the type of a declaration,
so that a product that the functor of a system gives keeps the declaration of the functor, which
names its fields, where the type that Lean infers unfolds it: a local that a {lit}`have` binds
takes the type of its value rather than the type the {lit}`have` ascribes, a morphism applied to an
argument the result of the morphism, and a component of a pair the type of the component.

A pair, a component of a pair, the map of a stream, and the unfold of a stream or a sequence take
the names of the fields of the pair from the type that the reading gives it, the pair itself, the
pair taken apart, an element of the stream mapped, and what the step of the unfold gives, as the
form of a pair follows from its type, which a later phase no longer knows. The function that maps an
option, a computation or two computations, or that a computation binds, takes every parameter at the
element of its value as the reading gives it, and its body expects the element of the type that its
place expects, or for a bind that type itself, so a pair that a step in a monad gives keeps its
fields. A pair takes first the type that its place expects of it: the type of an equation for its
sides, and the binder of the function for an argument. Lean infers a pair as the product of its
components, which names no fields, while the type that its place expects keeps the functor that
names them. The body of a function expects the codomain of the type that the function is expected
at, and the body of a binding and of an alternative the type that the whole is expected at. A
function that an erasure keeps, where its place expects a morphism of the category of types, expects
the codomain of the morphism, as Lean may infer the product of the components where the place keeps
a functor.

The constructor of a bundled structure that the theory labels, such as a coalgebra, builds the kind
of system that the type its place expects names, as every kind of system is built by the one
constructor of the structure.

A value bound to a name is read under a local that holds the value, so the type of the local
follows its value as the type of a local that a {lit}`have` of a theorem binds does. A match is
read as a pair taken apart where its matcher takes one discriminant apart by the eliminator of the
product, and a component of it again wherever the pattern nests a pair in a pair, in one alternative
that takes every component, and as an application of its matcher otherwise. A match on a natural
number by literals and a last pattern that takes every other number is read as the choice by the
equality of the number to every literal in turn, by the rule of the choice by a boolean, as no
target has a match of its own, and binds a number that is no local to the name of the last pattern,
so the number is computed once.

A branch of a choice by a decided proposition that takes a proof of the proposition or of its
negation is read as its body where the body never uses the proof, as no target holds a proof, and
the choice refuses otherwise.

A constant of which a rule of the translator tells is read with no lookup in the environment beyond
its arguments, as the rule alone gives its meaning.

A declaration of the theory that a term names takes the module that declares it, which a test
imports, so a declaration of no imported module has no term.
-/

public section

namespace Translator.Lean

open Falkara

/-- Gives the names that the fields of an object of a functor take, where the declaration of the
functor names them, by the names of the fields in the structure. -/
def recordFieldsOf? (rules : List Translation.Rule) (type : Lean.Expr) :
    Lean.MetaM (Option (List (Lean.Name × String))) := do
  return (← recordOf? rules type).map fun record ↦
    record.fields.map fun (field, name, _) ↦ (field, name)

/-- Gives the type of a term of a theorem as a target reads it, as {name}`normalizedOf` gives the
type of a declaration, or refuses with the reason where a morphism applies to no argument it takes,
a pair is taken apart that is no pair, or the fuel runs out. -/
def shapeOf (rules : List Translation.Rule) : Nat → Lean.Expr → Lean.MetaM Lean.Expr
  | 0, expression => Lean.throwError (Refusal.render (.fuel expression))
  | fuel + 1, expression => do
    if let .fvar binder := expression then
      if let some value ← binder.getValue? then return ← shapeOf rules fuel value
    if let .const name _ := expression.getAppFn then
      match expression.getAppArgs.toList with
      | [_, _, _, _, .app _ morphism, argument] =>
        if Translation.isStructural rules .coercion name then
          let shape ← shapeOf rules fuel morphism
          let codomain := match shape with
            | .forallE _ _ result _ => some (result.instantiate1 argument)
            | _ => (morphismOf? rules shape).map Prod.snd
          let some codomain := codomain
            | Lean.throwError (Refusal.render (.noApplicableMorphism morphism shape))
          return codomain
      | [_, _, pair] =>
        let first := Translation.isStructural rules .first name
        if first || Translation.isStructural rules .second name then
          let shape ← shapeOf rules fuel pair
          -- A component of a product that a functor gives is the field of its record.
          if let some (_, _, component) := (← recordOf? rules shape).bind
              (·.fields.find? (·.1 == if first then `fst else `snd)) then
            return ← normalizedOf rules component
          match shape with
          | .app (.app (.const product _) firstType) secondType =>
            unless Translation.formerOf? rules product == some .product do
              Lean.throwError (Refusal.render (.noPair pair shape))
            return if first then firstType else secondType
          | shape => Lean.throwError (Refusal.render (.noPair pair shape))
      | _ => pure ()
    normalizedOf rules (← Lean.instantiateMVars (← Lean.Meta.inferType expression)).headBeta

/-- Gives the module that declares a declaration of a term, which a test imports, or refuses where
the declaration lies in no imported module. -/
def testModuleOf (name : Lean.Name) : Lean.MetaM Unit := do
  let environment ← Lean.getEnv
  let some index := environment.getModuleIdxFor? name
    | Lean.throwError (Refusal.render (.noTestModule name))
  unless environment.header.moduleNames[index.toNat]? matches some (.str _ _) do
    Lean.throwError (Refusal.render (.noTestModule name))

/-- Gives what the environment tells of the constant of an application, at the type that its place
expects of it where the place expects one, where no rule of the translator holds there: a field of
a structure that the theory labels, the constructor of a structure that the theory gives a
counterpart, the constructor of a bundled structure that the theory labels at the declaration of
the theory that the expected type names, a function or a value that the theory gives a counterpart,
or nothing, in that order. -/
def headOf (packageNamespace name : Lean.Name) (expected : Option Lean.Expr)
    (arguments : List Lean.Expr) : Lean.MetaM Head := do
  let environment ← Lean.getEnv
  if let some projection := environment.getProjectionFnInfo? name then
    -- A field of a structure of Mathlib is written where a declaration of the theory labels the
    -- structure, such as `Coalgebra` for `CategoryTheory.Endofunctor.Coalgebra`.
    if (ExportTypeScript.exportsOf environment).any fun declared ↦
        ExportTypeScript.labels environment declared.declaration name.getPrefix then
      if let (.str _ field, some _) := (name, arguments[projection.numParams]?) then
        return .projection (← fieldNameOf name.getPrefix (.mkSimple field)) projection.numParams
  if let some (.ctorInfo constructor) := environment.find? name then
    if ExportTypeScript.isExported environment constructor.induct then
      testModuleOf constructor.induct
      return .constructor (← declarationReferenceOf packageNamespace constructor.induct)
        (← (Lean.getStructureFields environment constructor.induct).toList.mapM
          (fieldNameOf constructor.induct))
        constructor.numParams
    -- A bundled structure of Mathlib is built as the kind of system that the expected type names,
    -- such as `StreamCoalgebra` for `CategoryTheory.Endofunctor.Coalgebra.mk`.
    if let some type := expected then
      let kind := type.getAppFn.constName
      if ExportTypeScript.isExported environment kind &&
          (← Lean.Meta.whnfR type).isAppOf constructor.induct &&
          (ExportTypeScript.exportsOf environment).any fun declared ↦
            ExportTypeScript.labels environment declared.declaration constructor.induct then
        testModuleOf kind
        let fields ← (Lean.getStructureFields environment constructor.induct).toList.mapM
          (fieldNameOf constructor.induct)
        let types ← (arguments.drop constructor.numParams).mapM fun argument ↦ do
          return (← Lean.Meta.whnfR (← Lean.Meta.inferType argument)).isSort
        return .bundle (← declarationReferenceOf packageNamespace kind) (fields.zip types)
          constructor.numParams
  if ExportTypeScript.isExported environment name &&
      !(environment.find? name matches some (.thmInfo _)) then
    match ← kindOf name with
    | .function =>
      testModuleOf name
      -- A function without parameters takes implicit binders alone, its type parameters.
      let nullary ← Lean.Meta.forallTelescope (← Lean.getConstInfo name).type fun binders _ ↦
        binders.allM fun binder ↦ return !(← binder.fvarId!.getBinderInfo).isExplicit
      return .function (← declarationReferenceOf packageNamespace name) nullary
    | .value =>
      if arguments.isEmpty then
        testModuleOf name
        return .function (← declarationReferenceOf packageNamespace name) false
    | _ => pure ()
  return .plain

/-- Gives the type that an application expects of every argument, the binder of the type of its
function at the argument, and none from the first argument where the type shows no binder. -/
def domainsOf : List Lean.Expr → Lean.Expr → Lean.MetaM (List (Option Lean.Expr))
  | [], _ => return []
  | argument :: rest, type => do
    match ← Lean.Meta.whnf type with
    | .forallE _ domain body _ =>
      return some domain :: (← domainsOf rest (body.instantiate1 argument))
    | _ => return none :: rest.map fun _ ↦ none

/-- Gives the function that maps values, or that a computation binds, with every parameter at the
type of the element of its value as the reading gives it where Lean takes the parameter at that
type, which keeps the functor that names the fields of a pair where the binder of the function
names the product of its components alone, and the type that the function is expected at, the
function type of its parameters into a codomain, where the codomain is given and the function
takes a parameter for every value. -/
private def mappedFunctionOf (rules : List Translation.Rule) (fuel : Nat)
    (codomain : Option Lean.Expr) :
    List Lean.Expr → Lean.Expr → Lean.MetaM (Lean.Expr × Option Lean.Expr)
  | [], function => return (function, codomain)
  | value :: values, .lam binder domain body binderInfo => do
    let (body, type) ← mappedFunctionOf rules fuel codomain values body
    let domain ← match ← normalizedOf rules (← shapeOf rules fuel value).headBeta with
      | .app _ shape =>
        if !domain.hasLooseBVars && (← Lean.Meta.isDefEq shape domain) then pure shape
        else pure domain
      | _ => pure domain
    return (.lam binder domain body binderInfo, type.map (.forallE binder domain · binderInfo))
  | _, function => return (function, none)

/-- Unfolds a type head to a {lit}`forallE` where the type is a plain function type in a target,
stopping at morphisms, type formers, and the monad of Effect. -/
private def unfoldFunction? (rules : List Translation.Rule) (type : Lean.Expr) :
    Lean.MetaM (Option Lean.Expr) := do
  let type := type.cleanupAnnotations
  if type.isForall then return some type
  if isApplicationOf rules .hom type || isApplicationOf rules .typeHom type then return none
  if let .const head _ := type.getAppFn then
    if (Translation.formerOf? rules head).isSome then return none
    if ExportTypeScript.isExported (← Lean.getEnv) head &&
        (← effectLabelOf? rules) == some head then
      return none
  let reduced ← if isApplicationOf rules .functorObject type ||
      isApplicationOf rules .fromOpposite type then
      reducedOf rules type
    else Lean.Meta.whnfR type
  return if reduced.isForall then some reduced else none

/-- Gives the number of parameters that a type takes at once in a target, up to the first parameter
that is implicit, dependent, or a morphism of the category of types. -/
def arityOf (rules : List Translation.Rule) : Nat → Lean.Expr → Lean.MetaM Nat
  | 0, _ => return 0
  | fuel + 1, type => do
    match ← unfoldFunction? rules type with
    | some (.forallE _ _ body .default) =>
      if body.hasLooseBVar 0 then return 0
      return (← arityOf rules fuel body) + 1
    | _ => return 0

/-- Gives every parameter of a function type in a target, whether the type takes it explicitly
and the number of parameters that it takes at once. -/
private def parameterAritiesOf (rules : List Translation.Rule) :
    Nat → Lean.Expr → Lean.MetaM (List (Bool × Nat))
  | 0, _ => return []
  | fuel + 1, type => do
    let some (.forallE name domain body info) ← unfoldFunction? rules type | return []
    let arity ← arityOf rules 64 domain
    Lean.Meta.withLocalDecl name info domain fun parameter ↦ do
      return (info.isExplicit, arity) :: (← parameterAritiesOf rules fuel (body.instantiate1 parameter))

/-- Gives the number of parameters that the parameter at an index takes at once, and none past
the parameters. -/
private def capOf (parameters : List (Bool × Nat)) (index : Nat) : Nat :=
  (parameters[index]?.map (·.2)).getD 0

/-- Applies an expression to an argument, pushing the application inside a {lit}`let` binding and
beta-reducing. -/
private def pushApp (expression argument : Lean.Expr) : Lean.Expr :=
  match expression with
  | .letE name type value body nonDep => .letE name type value (pushApp body argument) nonDep
  | _ => (Lean.mkApp expression argument).headBeta

/-- Eta-expands an expression by a number of explicit parameters of its type, each by the name of
its binder, or by {lit}`argument` where the binder has no name of its own, unused in the context. -/
private def etaExpand (rules : List Translation.Rule) (type expression : Lean.Expr) :
    Nat → Lean.MetaM Lean.Expr
  | 0 => return expression
  | count + 1 => do
    let some (.forallE name domain body _) ← unfoldFunction? rules type | return expression
    let name := if name.hasMacroScopes || name.isAnonymous then `argument else name
    Lean.Meta.withLocalDeclD ((← Lean.getLCtx).getUnusedName name) domain fun parameter ↦ do
      Lean.Meta.mkLambdaFVars #[parameter] (← etaExpand rules (body.instantiate1 parameter)
        (pushApp expression parameter) count)

/-- A pattern tree that takes pairs apart, with leaves holding expressions or parameter indices. -/
private inductive PairTree (α : Type) where
  /-- A leaf component that the pattern binds. -/
  | leaf (value : α)
  /-- A pair taken apart, with the names of its fields where its type names them. -/
  | pair (fields : Option (List (Lean.Name × String))) (first second : PairTree α)

/-- Takes apart the leaf matching {lit}`target` into two components, or gives none if absent. -/
private def PairTree.split? (target first second : Lean.Expr)
    (fields : Option (List (Lean.Name × String))) : PairTree Lean.Expr → Option (PairTree Lean.Expr)
  | .leaf expression =>
    if expression == target then some (.pair fields (.leaf first) (.leaf second)) else none
  | .pair pairFields left right =>
    (left.split? target first second fields).map (.pair pairFields · right) |>.orElse fun _ ↦
      (right.split? target first second fields).map (.pair pairFields left ·)

/-- Replaces each leaf by a fallible function. -/
private def PairTree.mapOption {α β : Type} (f : α → Option β) : PairTree α → Option (PairTree β)
  | .leaf value => (f value).map .leaf
  | .pair fields first second => do
    return .pair fields (← first.mapOption f) (← second.mapOption f)

/-- Lists the leaf values of a pattern tree in order. -/
private def PairTree.leaves {α : Type} : PairTree α → List α
  | .leaf value => [value]
  | .pair _ first second => first.leaves ++ second.leaves

/-- Gives the pattern that binds every component to the name at its index. -/
private def PairTree.named (names : Array Lean.Name) : PairTree Nat → PairPattern
  | .leaf index => .name (names[index]?.getD .anonymous)
  | .pair fields first second => .pair fields (first.named names) (second.named names)

/-- Reads the pattern by which the body of a matcher takes a pair apart, where the eliminator of the
product takes apart a component again and again until the alternative takes the components. -/
private def splitOf (rules : List Translation.Rule) (alternative : Lean.Expr) :
    Nat → PairTree Lean.Expr → Lean.Expr → Lean.MetaM (Option (PairTree Lean.Expr × Array Lean.Expr))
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

/-- Matches a single-alternative {lit}`match` expression that takes a pair apart, its components
again where they are pairs, giving its discriminant, its pattern by the indices of the parameters of
its alternative, their number, and its alternative lambda. -/
private def matchPair? (rules : List Translation.Rule) (fuel : Nat) (expression : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × PairTree Nat × Nat × Lean.Expr)) := do
  let some matcher ← Lean.Meta.matchMatcherApp? expression | return none
  let (#[pair], #[alternative], #[{ numFields, numOverlaps := 0, hasUnitThunk := false }], #[]) :=
      (matcher.discrs, matcher.alts, matcher.altInfos, matcher.remaining)
    | return none
  if numFields < 2 then return none
  let information ← Lean.getConstInfo matcher.matcherName
  let some definition := information.value? | return none
  -- The body of the matcher at the arguments of the match, whose alternative is the one of the
  -- match.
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

/-- Gives the choice that a match on a natural number by literals and a last pattern that takes
every other number makes, as the choice by the equality of the number to every literal in turn,
the alternative of the first literal that it equals, and the last alternative at the number where
it equals none, binding the number to the name of the last pattern where it is no local, or none
where the expression is no such match. -/
private def matchLiterals? (rules : List Translation.Rule) (expression : Lean.Expr) :
    Lean.MetaM (Option Lean.Expr) := do
  let some matcher ← Lean.Meta.matchMatcherApp? expression | return none
  let (#[discriminant], #[]) := (matcher.discrs, matcher.remaining) | return none
  let some last := matcher.alts.back? | return none
  let literals := matcher.alts.toList.dropLast
  if literals.isEmpty then return none
  let .const natural _ := (← Lean.Meta.whnfR (← Lean.Meta.inferType discriminant)).getAppFn
    | return none
  unless Translation.formerOf? rules natural == some Core.Former.natural do return none
  -- The choice of a core takes one type, which the motive gives every number alike.
  let .lam _ _ motiveBody _ := matcher.motive | return none
  if motiveBody.hasLooseBVars then return none
  let some choice := rules.find? fun (rule : Translation.Rule) ↦
      rule.action == .primitive .booleanCond && rule.arity == 4 && rule.domain == .every
    | return none
  -- The literal of every alternative but the last, which takes the one value of the type of one
  -- value alone, and the last, which takes the number.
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
      let .lam _ _ body _ := alternative | Lean.throwError (Refusal.render (.noTestExpression
        expression))
      if body.hasLooseBVar 0 then
        Lean.throwError (Refusal.render (.noTestExpression expression))
      return Lean.mkApp4 (.const choice.constant [level]) motiveBody
        (← Lean.Meta.mkDecide (← Lean.Meta.mkEq number literal)) (body.lowerLooseBVars 1 1) rest
  if discriminant.isFVar then return some (← chain discriminant)
  Lean.Meta.withLetDecl ((← Lean.getLCtx).getUnusedName binderName)
      (← Lean.Meta.inferType discriminant) discriminant fun number ↦ do
    return some (← Lean.Meta.mkLetFVars #[number] (← chain number))

/-- Gives an expression of a type that the reading reads as a value of the type, the value as Lean
writes it: a number by its numeral, after the negation where it is negative, a boolean by its
constructor, a character and a string by their literals, a pair and a list by their components, and
a structure by its constructor, or none where the value has no such expression, as a float or a
rational number that is no integer. -/
partial def expressionOf? (type : Lean.Expr) : Core.Value → OptionT Lean.MetaM Lean.Expr
  | .natural value | .integer _ (.ofNat value) => Lean.Meta.mkNumeral type value
  | .integer _ (.negSucc value) => do
    Lean.Meta.mkAppM ``Neg.neg #[← Lean.Meta.mkNumeral type (value + 1)]
  | .rational numerator 1 => expressionOf? type (.integer .integer numerator)
  | .float value => do
    guard (value.toBits == 0)
    Lean.Meta.mkNumeral type 0
  | .boolean value => pure (Lean.toExpr value)
  | .character value => pure (Lean.mkApp (Lean.mkConst ``Char.ofNat) (Lean.mkRawNatLit value.toNat))
  | .string value => pure (Lean.mkStrLit value)
  | .pair first second => do
    Lean.Meta.mkAppM ``Prod.mk
      #[← expressionOf? type.appFn!.appArg! first, ← expressionOf? type.appArg! second]
  | .array elements => do
    Lean.Meta.mkListLit type.appArg! (← elements.mapM (expressionOf? type.appArg!))
  | .structure _ fields => do
    let .const structureName levels := type | failure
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

mutual

/-- Reads the remaining arguments of an application in chunks of the arity of the head type,
eta-expanding a partial application. -/
private def reifyExtra (rules : List Translation.Rule) (packageNamespace : Lean.Name)
    (fuel : Nat) (expected : Option Lean.Expr) (cap : Nat) (head : Lean.Expr) (headTree : TermTree)
    (extra : List Lean.Expr) : Lean.MetaM TermTree := do
  match fuel, extra with
  | 0, _ => Lean.throwError (Refusal.render (.fuel head))
  | _, [] => return headTree
  | fuel + 1, extra =>
    let headType ← Lean.Meta.inferType head
    let chunkArity := max 1 (← arityOf rules 64 headType)
    if extra.length < chunkArity then
      let applied := Lean.mkAppN head extra.toArray
      let expanded ← etaExpand rules (← Lean.Meta.inferType applied) applied
        (chunkArity - extra.length)
      return ← reifyTerm rules packageNamespace fuel expected expanded cap
    let chunk := extra.take chunkArity
    let parameters ← parameterAritiesOf rules 64 headType
    let trees ← ((chunk.zip (← domainsOf chunk headType))).zipIdx.mapM
      fun ((argument, domain), index) ↦
        reifyTerm rules packageNamespace fuel domain argument (capOf parameters index)
    let applied := Lean.mkAppN head chunk.toArray
    reifyExtra rules packageNamespace fuel expected cap applied (.call headTree trees applied)
      (extra.drop chunkArity)

/-- Folds leading pair destructuring matches on multi-argument binders into {name}`TermBinder.pair`
and reifies the lambda body. -/
private def finishLambda (rules : List Translation.Rule) (packageNamespace : Lean.Name)
    (fuel : Nat) (expected : Option Lean.Expr) (fvars : List Lean.FVarId)
    (binders : List (Lean.FVarId × TermBinder)) (expression source : Lean.Expr) :
    Lean.MetaM TermTree := do
  match fuel with
  | 0 => Lean.throwError (Refusal.render (.fuel source))
  | fuel + 1 =>
    if binders.length > 1 then
      if let some (.fvar id, leaves, count, alternative) ← matchPair? rules fuel expression then
        if binders.any fun (fvar, binder) ↦ fvar == id && binder.pair.isNone then
          let folded ← Lean.Meta.lambdaBoundedTelescope alternative count fun components inner ↦ do
            let some components := components.mapM (·.fvarId?) | return none
            unless components.size == count do return none
            if inner.containsFVar id then return none
            let pattern := leaves.named (← components.mapM (·.getUserName))
            let updated := binders.map fun (fvar, binder) ↦
              if fvar == id then (fvar, { binder with pair := some pattern }) else (fvar, binder)
            return some (← finishLambda rules packageNamespace fuel expected
              (components.toList ++ fvars) updated inner source)
          if let some tree := folded then return tree
    let body ← reifyTerm rules packageNamespace fuel expected expression
    let codomain := expected.filter fun type ↦ fvars.all (!type.containsFVar ·)
    return .lambda (binders.reverse.map Prod.snd) body codomain source

/-- Peels {lit}`remaining` binders of one positional function stage, eta-expanding a short body. -/
private def reifyLambda (rules : List Translation.Rule) (packageNamespace : Lean.Name)
    (fuel remaining : Nat) (expected : Option Lean.Expr) (fvars : List Lean.FVarId)
    (binders : List (Lean.FVarId × TermBinder)) (expression source : Lean.Expr) :
    Lean.MetaM TermTree := do
  match fuel, remaining with
  | 0, _ => Lean.throwError (Refusal.render (.fuel source))
  | fuel + 1, 0 =>
    finishLambda rules packageNamespace fuel expected fvars binders expression source
  | fuel + 1, remaining + 1 =>
    match expression with
    | .lam name domain body binderInfo =>
      Lean.Meta.withLocalDecl name binderInfo domain fun parameter ↦ do
        let codomain := match ← expected.bindM (unfoldFunction? rules) with
          | some (.forallE _ _ result _) => some (result.instantiate1 parameter)
          | _ => none
        let id := parameter.fvarId!
        reifyLambda rules packageNamespace fuel remaining codomain (id :: fvars)
          ((id, { name, domain, used := body.hasLooseBVar 0 }) :: binders)
          (body.instantiate1 parameter) source
    | _ =>
      let expanded ← etaExpand rules (← expected.getDM (Lean.Meta.inferType expression)) expression
        (remaining + 1)
      if expanded != expression then
        reifyLambda rules packageNamespace fuel (remaining + 1) expected fvars binders expanded
          source
      else
        finishLambda rules packageNamespace fuel expected fvars binders expression source

/-- Gives the tree of a term of a theorem or a definition at the type that its place expects of it,
where the place expects one, or refuses with the reason where the type of a pair that it takes
apart or of a stream that it maps has no reading, or the fuel runs out. -/
def reifyTerm (rules : List Translation.Rule) (packageNamespace : Lean.Name) :
    Nat → Option Lean.Expr → Lean.Expr → (cap : Nat := 0) → Lean.MetaM TermTree
  | 0, _, expression, _ => Lean.throwError (Refusal.render (.fuel expression))
  | fuel + 1, expected, expression, cap => do
    -- A value other than a function, at a place that takes parameters at once, takes them at once
    -- by an eta-expansion where its type takes another number of them.
    if cap > 0 && !expression.isLambda && !expression.isLet then
      let actualType ← Lean.Meta.inferType expression
      if (← arityOf rules 64 actualType) != cap then
        let expanded ← etaExpand rules (expected.getD actualType) expression cap
        if expanded != expression then
          return ← reifyTerm rules packageNamespace fuel expected expanded cap
    match expression with
    | .fvar binder => return .bound (← binder.getUserName).toString expression
    | .lit (.natVal value) => return .literal value expression
    | .lit (.strVal value) => return .text value expression
    -- An annotation, such as that of a borrowed parameter on the type of a numeral, reads as the
    -- expression it annotates.
    | .mdata _ annotated => reifyTerm rules packageNamespace fuel expected annotated cap
    | .lam .. =>
      let arity ← if cap > 0 then pure cap else do
        pure (max 1 (← arityOf rules 64 (← expected.getDM (Lean.Meta.inferType expression))))
      reifyLambda rules packageNamespace fuel arity expected [] [] expression expression
    | .letE name type value body _ =>
      let tree ← reifyTerm rules packageNamespace fuel (some type) value
      Lean.Meta.withLetDecl name type value fun binding ↦ do
        return .bind name tree
          (← reifyTerm rules packageNamespace fuel expected (body.instantiate1 binding) cap)
          expression
    | _ =>
      let function := expression.getAppFn
      let arguments := expression.getAppArgs.toList
      -- The application of the function to its first arguments, called with the rest.
      let callRest := fun (count : Nat) ↦ do
        let head := Lean.mkAppN function (arguments.take count).toArray
        reifyExtra rules packageNamespace fuel expected cap head
          (← reifyTerm rules packageNamespace fuel none head) (arguments.drop count)
      let .const name _ := function
        | if expression.isApp then callRest 0 else return .other expression
      if let some choice ← matchLiterals? rules expression then
        return ← reifyTerm rules packageNamespace fuel expected choice cap
      if let some (pair, leaves, count, alternative) ← matchPair? rules fuel expression then
        let tree ← reifyTerm rules packageNamespace fuel none pair
        let destructured ← Lean.Meta.lambdaBoundedTelescope alternative count
          fun components body ↦ do
            let some components := components.mapM (·.fvarId?) | return none
            unless components.size == count do return none
            let names ← components.mapM (·.getUserName)
            return some (TermTree.destructure tree (leaves.named names)
              (← reifyTerm rules packageNamespace fuel expected body cap) expression)
        if let some tree := destructured then return tree
      let information ← Lean.Meta.getFunInfoNArgs function arguments.length
      let explicit := (List.range arguments.length).map fun index ↦
        (information.paramInfo[index]?.map (·.isExplicit)).getD true
      let domain : Translation.Domain := match arguments.head?.map Lean.Expr.getAppFn with
        | some (Lean.Expr.const domain _) => .constant domain
        | some (Lean.Expr.fvar _) => .parameter
        | _ => .every
      let rule := Translation.ruleOf? rules name arguments.length domain
      -- An unfolding reads the definition of the constant at the arguments instead.
      if rule.any (·.action == .unfold) then
        if let some unfolded ← Lean.Meta.unfoldDefinition? expression then
          return ← reifyTerm rules packageNamespace fuel expected unfolded.headBeta cap
      if rule.isNone then
        -- A constant applied to more arguments than its rule takes calls the value of the rule with
        -- the rest.
        if let some prefixRule := rules.find? fun candidate ↦
            candidate.constant == name && candidate.arity < arguments.length &&
              Translation.ruleOf? rules name candidate.arity domain == some candidate then
          return ← callRest prefixRule.arity
        -- A primitive applied to fewer arguments than its rule takes takes the rest by an
        -- eta-expansion.
        if let some primitiveRule := rules.find? fun candidate ↦
            candidate.constant == name && arguments.length < candidate.arity &&
              candidate.action matches .primitive _ &&
              (candidate.domain == .every || candidate.domain == domain) then
          let expanded ← etaExpand rules (← Lean.Meta.inferType expression) expression
            (primitiveRule.arity - arguments.length)
          if expanded != expression then
            return ← reifyTerm rules packageNamespace fuel expected expanded cap
      let declared ← Lean.Meta.inferType function
      let parameters ← parameterAritiesOf rules 64 declared
      let head ← if rule.isNone then headOf packageNamespace name expected arguments else pure .plain
      -- A function of the theory applied to fewer explicit arguments than it takes takes the rest by
      -- an eta-expansion, and one applied to more, as a field applied to arguments, calls its value
      -- with the rest.
      if head matches .function _ false then
        let missing := parameters.countP (·.1) - explicit.count true
        if explicit.contains true && missing > 0 then
          let expanded ← etaExpand rules (← Lean.Meta.inferType expression) expression missing
          return ← reifyTerm rules packageNamespace fuel expected expanded cap
        if arguments.length > parameters.length && !parameters.isEmpty then
          return ← callRest parameters.length
      if let .projection _ count := head then
        if arguments.length > count + 1 then return ← callRest (count + 1)
      let domains ← domainsOf arguments declared
      -- The function that maps an option, a sum, a computation, two computations, or a stream in a
      -- monad, or that a computation binds, by the indices of the function and of the values, and
      -- whether it binds.
      let mapped? : Option (Nat × List Nat × Bool) := match rule with
        | some { action := .primitive .optionMap, .. } => some (2, [3], false)
        | some { action := .primitive .monadMap, .. } | some { action := .primitive .sumMap, .. }
        | some { action := .primitive .monadicStreamMap, .. } => some (4, [5], false)
        | some { action := .primitive .monadBind, .. } => some (5, [4], true)
        | some { action := .primitive .monadMap₂, .. } => some (5, [6, 7], false)
        | _ => none
      -- Such a function takes its parameters at the types of the elements of the values as the
      -- reading gives them, and is expected at the type whose codomain is the element of the type
      -- that its place expects, or for a bind that type itself.
      let (arguments, domains) ← match mapped? with
        | some (functionIndex, valueIndices, binds) => do
          let codomain ← match expected with
            | some type => do
              match ← normalizedOf rules type with
              | shape@(.app _ element) => pure (some (if binds then shape else element))
              | _ => pure none
            | none => pure none
          match arguments[functionIndex]? with
          | some function => do
            let (function, type) ← mappedFunctionOf rules fuel codomain
              (valueIndices.filterMap (arguments[·]?)) function
            pure (arguments.set functionIndex function,
              type.elim domains (domains.set functionIndex ∘ some))
          | none => pure (arguments, domains)
        | none =>
          -- A branch of a dependent choice takes a proof of the proposition or of its negation,
          -- which the reading strips where the body never uses the proof.
          match rule with
          | some { action := .primitive .booleanCond, .. } =>
            let branchStart := arguments.length - 2
            let pairs ← (arguments.zip domains).zipIdx.mapM fun ((argument, domain), index) ↦ do
              if index < branchStart then return (argument, domain)
              let dependent ← match domain with
                | some (.forallE _ prop _ _) => Lean.Meta.isProp prop
                | _ => pure false
              if dependent then
                let .lam _ _ body _ := argument
                  | Lean.throwError (Refusal.render (.proofBranch expression))
                if body.hasLooseBVar 0 then
                  Lean.throwError (Refusal.render (.proofBranch expression))
                let branchDomain := expected.orElse fun _ ↦ match domain with
                  | some (.forallE _ _ codomain _) =>
                    if codomain.hasLooseBVar 0 then none else some (codomain.lowerLooseBVars 1 1)
                  | _ => none
                return (body.lowerLooseBVars 1 1, branchDomain)
              else return (argument, expected.orElse fun _ ↦ domain)
            pure (pairs.map Prod.fst, pairs.map Prod.snd)
          | some { action := .primitive .monadPure, .. } =>
            match expected with
            | some type => do
              match ← normalizedOf rules type with
              | .app _ element => pure (arguments, domains.set 3 (some element))
              | _ => pure (arguments, domains)
            | none => pure (arguments, domains)
          | _ => pure (arguments, domains)
      -- The morphism that a function gives, or an erasure, expected at a morphism of the category
      -- of types keeps a function into the codomain of the morphism, so the body of the function
      -- expects the codomain that its place names rather than the one Lean infers.
      let kept? := match rule with
        | some { action := .erase kept, .. } => some kept
        | some { action := .structural .morphism, .. } => some (arguments.length - 1)
        | _ => none
      let domains ← match kept?, expected with
        | some kept, some type => do
          let codomain := (morphismOf? rules (← normalizedOf rules type)).map Prod.snd
          pure (match domains[kept]?, codomain with
            | some (some (.forallE binder argument _ binderInfo)), some codomain =>
              domains.set kept (some (.forallE binder argument codomain binderInfo))
            | _, _ => domains)
        | _, _ => pure domains
      -- Every argument takes at once the parameters that the parameter of the declaration takes at
      -- once, save a branch of a choice, which takes the parameters that the choice itself takes.
      let isCondBranch := fun (index : Nat) ↦
        rule matches some { action := .primitive .booleanCond, .. } && index + 2 ≥ arguments.length
      let trees ← (arguments.zip domains).zipIdx.mapM fun ((argument, domain), index) ↦
        reifyTerm rules packageNamespace fuel domain argument
          (if isCondBranch index then cap else capOf parameters index)
      let typed := (trees.zip explicit).map fun (tree, isExplicit) ↦ TermArgument.mk tree isExplicit
      -- An element of an array by its index takes the default of its type, which Lean gives beyond
      -- the end of the array, as an explicit argument after the others in place of the instance
      -- that gives it.
      let typed ← match rule, arguments with
        | some { action := .primitive .arrayGet, .. }, [_, _, element, _, _, inhabited, _, _] => do
          let element ← Lean.instantiateMVars element
          let default ← Lean.Meta.mkAppOptM ``Inhabited.default #[element, inhabited]
          let value ← match Evaluate.literalOf (← Lean.getEnv) packageNamespace name fuel element
              default with
            | .ok value => pure value
            | .error reason => Lean.throwError (Refusal.render reason)
          let some default ← (expressionOf? element value).run
            | Lean.throwError (Refusal.render (.noValue name element))
          pure (typed.eraseIdx 5 ++
            [.mk (← reifyTerm rules packageNamespace fuel (some element) default) true])
        | _, _ => pure typed
      match rule with
      | some rule =>
        let fields ← match rule.action, arguments with
          | .structural .pair, _ => do
            -- A pair takes the fields that the type its place expects names, and those of its own
            -- type otherwise, as Lean infers a pair as the product of its components alone.
            let expectedFields ← match expected with
              | some type => recordFieldsOf? rules (← normalizedOf rules type)
              | none => pure none
            match expectedFields with
            | some fields => pure (some fields)
            | none => recordFieldsOf? rules (← shapeOf rules fuel expression)
          | .structural .first, [_, _, pair] | .structural .second, [_, _, pair] =>
            recordFieldsOf? rules (← shapeOf rules fuel pair)
          | .primitive .streamMap, [_, _, _, stream] | .primitive .sequenceMap, [_, _, _, stream] =>
            match ← shapeOf rules fuel stream with
            | .app _ element => recordFieldsOf? rules element
            | _ => pure none
          | .primitive .streamUnfold, [_, _, step, _]
          | .primitive .sequenceUnfold, [_, _, step, _] =>
            -- A step that gives the object of a functor whose declaration names its fields, as the
            -- structure of a coalgebra does, gives a record where the unfold takes a pair, within
            -- an option for a sequence.
            match ← Lean.Meta.whnf (← shapeOf rules fuel step) with
            | .forallE _ _ codomain _ =>
              if codomain.hasLooseBVars then pure none else
              -- The category of types gives its objects through `fun X ↦ X`, which a beta step
              -- removes.
              match rule.action, ← normalizedOf rules codomain.headBeta with
              | .primitive .sequenceUnfold, .app _ element => recordFieldsOf? rules element
              | .primitive .sequenceUnfold, _ => pure none
              | _, codomain => recordFieldsOf? rules codomain
            | _ => pure none
          | .primitive .streamMapAccum, [_, _, _, step, _, _] =>
            -- The step of an accumulating map that gives the object of a functor whose declaration
            -- names its fields gives a record where the map takes a pair.
            match ← Lean.Meta.whnf (← shapeOf rules fuel step) with
            | .forallE _ _ (.forallE _ _ codomain _) _ =>
              if codomain.hasLooseBVars then pure none
              else recordFieldsOf? rules (← normalizedOf rules codomain.headBeta)
            | _ => pure none
          | _, _ => pure none
        return .apply name .plain typed fields expression
      | none =>
        return .apply name head typed none expression

end

end Translator.Lean
