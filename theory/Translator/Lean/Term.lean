/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Lean.Meta.WHNF
public import Translator.Lean.Reify
public import Translator.Refusal

import Lean.Meta.Match.MatcherApp.Basic
import Translator.Fresh
import Translator.Lean.Evaluate
import Translator.Lean.Reify.Declaration

/-!
# Term

The module defines the single-pass reading of an expression of Lean into a term of the core:
locals, natural number, character, string, and list literals, applications of constants by the
rules of the translator or by what the environment tells of the constant, applications of local
functions, positional functions with immediate pair destructuring, bindings, matches that take a
pair apart or match natural numbers by literals, and dependent choices whose branches ignore their
proofs, resolving types on demand inside {name}`Lean.MetaM` and refusing inside the active local
context so every refusal names the locals in scope.
-/

public section

namespace Translator.Lean

open Falkara

/-- What the translation of a Lean expression into a core term knows beyond the expression. -/
structure TermContext where
  /-- The rules of the translator. -/
  rules : List Translation.Rule
  /-- The namespace of the package whose declarations the term may reference. -/
  packageNamespace : Lean.Name
  /-- The streams that a test draws, by their names. -/
  streams : List String := []
  /-- The reason why the target does not implement a primitive, where it does not. -/
  unavailable : Core.Primitive → Option String
  /-- Gives the type of the core that a type of Lean takes where a target cannot infer it, such as
  the parameter of a function, a lambda codomain, or the carrier of a structure. -/
  typeOf : Lean.Expr → Lean.MetaM (Option Core.TypeTerm) := fun _ ↦ return none

/-- Throws a refusal rendered in the current local context. -/
private def refuse {α : Type} (refusal : Refusal) : Lean.MetaM α :=
  Lean.throwError refusal.render

/-- Gives the names that the fields of an object of a functor take, where the declaration of the
functor names them, by the names of the fields in the structure. -/
def recordFieldsOf? (rules : List Translation.Rule) (type : Lean.Expr) :
    Lean.MetaM (Option (List (Lean.Name × String))) := do
  return (← recordOf? rules type).map fun record ↦
    record.fields.map fun (field, name, _) ↦ (field, name)

/-- Gives the pair of field names for {lit}`fst` and {lit}`snd`, where a record names both. -/
private def pairFieldsOf (fields : Option (List (Lean.Name × String))) : Option (String × String) :=
  fields.bind fun names ↦ do return (← names.lookup `fst, ← names.lookup `snd)

/-- Gives the component of a pair as a record field or a tuple element. -/
private def pairComponentOf (fields : Option (List (Lean.Name × String))) (pair : Core.Term)
    (field : Lean.Name) (index : Nat) : Core.Term :=
  match fields.bind (·.lookup field) with
  | some name => .field pair name
  | none => .element pair index

/-- Gives the type of a term of a theorem as a target reads it, as {name}`normalizedOf` gives the
type of a declaration, or refuses where a morphism applies to no argument it takes, a pair is taken
apart that is no pair, or the fuel runs out. -/
def shapeOf (rules : List Translation.Rule) : Nat → Lean.Expr → Lean.MetaM Lean.Expr
  | 0, expression => refuse (.fuel expression)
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
          let some codomain := codomain | refuse (.noApplicableMorphism morphism shape)
          return codomain
      | [_, _, pair] =>
        let first := Translation.isStructural rules .first name
        if first || Translation.isStructural rules .second name then
          let shape ← shapeOf rules fuel pair
          if let some (_, _, component) := (← recordOf? rules shape).bind
              (·.fields.find? (·.1 == if first then `fst else `snd)) then
            return ← normalizedOf rules component
          match shape with
          | .app (.app (.const product _) firstType) secondType =>
            unless Translation.formerOf? rules product == some .product do
              refuse (.noPair pair shape)
            return if first then firstType else secondType
          | shape => refuse (.noPair pair shape)
      | _ => pure ()
    normalizedOf rules (← Lean.instantiateMVars (← Lean.Meta.inferType expression)).headBeta

/-- Checks that a declaration lies in an imported module, or refuses. -/
def testModuleOf (name : Lean.Name) : Lean.MetaM Unit := do
  let environment ← Lean.getEnv
  let some index := environment.getModuleIdxFor? name | refuse (.noTestModule name)
  unless environment.header.moduleNames[index.toNat]? matches some (.str _ _) do
    refuse (.noTestModule name)

/-- What the environment tells of a non-rule constant head of an application. -/
private inductive Head where
  | plain
  | projection (field : String) (parameters : Nat)
  | constructor (reference : Core.Reference) (fields : List String) (parameters : Nat)
  | bundle (reference : Core.Reference) (fields : List (String × Bool)) (parameters : Nat)
  | function (reference : Core.Reference) (nullary : Bool)

/-- Resolves what the environment tells of a non-rule constant at its expected type and
arguments. -/
private def headOf (packageNamespace name : Lean.Name) (expected : Option Lean.Expr)
    (arguments : List Lean.Expr) : Lean.MetaM Head := do
  let environment ← Lean.getEnv
  if let some projection := environment.getProjectionFnInfo? name then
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
      let nullary ← Lean.Meta.forallTelescope (← Lean.getConstInfo name).type fun binders _ ↦
        binders.allM fun binder ↦ return !(← binder.fvarId!.getBinderInfo).isExplicit
      return .function (← declarationReferenceOf packageNamespace name) nullary
    | .value =>
      if arguments.isEmpty then
        testModuleOf name
        return .function (← declarationReferenceOf packageNamespace name) false
    | _ => pure ()
  return .plain

/-- Gives the type that an application expects of each argument. -/
private def domainsOf : List Lean.Expr → Lean.Expr → Lean.MetaM (List (Option Lean.Expr))
  | [], _ => return []
  | argument :: rest, type => do
    match ← Lean.Meta.whnf type with
    | .forallE _ domain body _ =>
      return some domain :: (← domainsOf rest (body.instantiate1 argument))
    | _ => return none :: rest.map fun _ ↦ none

/-- Gives the rule domain of the first argument of an application. -/
private def domainOf (arguments : List Lean.Expr) : Translation.Domain :=
  match arguments.head?.map (fun (e : Lean.Expr) ↦ e.consumeMData.getAppFn) with
  | some (.const domain _) => .constant domain
  | some (.fvar _) => .parameter
  | _ => .every

/-- Rewrites a mapping or binding callback so its parameter types retain functor record shapes from
the mapped values. -/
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

/-- Unfolds a type head to a {lit}`forallE` where the type is a plain function type in a target. -/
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

/-- Gives the number of parameters that a type takes at once in a target. -/
def arityOf (rules : List Translation.Rule) : Nat → Lean.Expr → Lean.MetaM Nat
  | 0, _ => return 0
  | fuel + 1, type => do
    match ← unfoldFunction? rules type with
    | some (.forallE _ _ body .default) =>
      if body.hasLooseBVar 0 then return 0
      return (← arityOf rules fuel body) + 1
    | _ => return 0

/-- Gives for each parameter of a function type whether it is explicit and its positional arity. -/
private def parameterAritiesOf (rules : List Translation.Rule) :
    Nat → Lean.Expr → Lean.MetaM (List (Bool × Nat))
  | 0, _ => return []
  | fuel + 1, type => do
    let some (.forallE name domain body info) ← unfoldFunction? rules type | return []
    let arity ← arityOf rules 64 domain
    Lean.Meta.withLocalDecl name info domain fun parameter ↦ do
      let rest ← parameterAritiesOf rules fuel (body.instantiate1 parameter)
      return (info.isExplicit, arity) :: rest

/-- Applies an expression to an argument, pushing the application inside a {lit}`let` binding. -/
private def pushApp (expression argument : Lean.Expr) : Lean.Expr :=
  match expression with
  | .letE name type value body nonDep => .letE name type value (pushApp body argument) nonDep
  | _ => (Lean.mkApp expression argument).headBeta

/-- Eta-expands an expression by a number of explicit parameters of its type. -/
private def etaExpand (rules : List Translation.Rule) (type expression : Lean.Expr) :
    Nat → Lean.MetaM Lean.Expr
  | 0 => return expression
  | count + 1 => do
    let some (.forallE name domain body _) ← unfoldFunction? rules type | return expression
    let name := if name.hasMacroScopes || name.isAnonymous then `argument else name
    Lean.Meta.withLocalDeclD ((← Lean.getLCtx).getUnusedName name) domain fun parameter ↦ do
      Lean.Meta.mkLambdaFVars #[parameter] (← etaExpand rules (body.instantiate1 parameter)
        (pushApp expression parameter) count)

/-- A pattern tree taking pairs apart, with leaves holding expressions, indices, or binder names. -/
inductive PairTree (α : Type) where
  /-- A leaf component that the pattern binds. -/
  | leaf (value : α)
  /-- A pair taken apart, with the names of its fields where its type names them. -/
  | pair (fields : Option (List (Lean.Name × String))) (first second : PairTree α)

private def PairTree.split? (target first second : Lean.Expr)
    (fields : Option (List (Lean.Name × String))) : PairTree Lean.Expr → Option (PairTree Lean.Expr)
  | .leaf expression =>
    if expression == target then some (.pair fields (.leaf first) (.leaf second)) else none
  | .pair pairFields left right =>
    (left.split? target first second fields).map (.pair pairFields · right) |>.orElse fun _ ↦
      (right.split? target first second fields).map (.pair pairFields left ·)

private def PairTree.mapOption {α β : Type} (f : α → Option β) : PairTree α → Option (PairTree β)
  | .leaf value => (f value).map .leaf
  | .pair fields first second => do
    return .pair fields (← first.mapOption f) (← second.mapOption f)

private def PairTree.leaves {α : Type} : PairTree α → List α
  | .leaf value => [value]
  | .pair _ first second => first.leaves ++ second.leaves

private def PairTree.named (names : Array Lean.Name) : PairTree Nat → PairTree Lean.Name
  | .leaf index => .leaf (names[index]?.getD .anonymous)
  | .pair fields first second => .pair fields (first.named names) (second.named names)

private def PairTree.toPattern (source : Lean.Expr) : PairTree Lean.Name → Lean.MetaM Core.Pattern
  | .leaf name =>
    if name.hasMacroScopes then refuse (.unnamedBinder source) else return .name name.toString
  | .pair fields first second =>
    return .pair (pairFieldsOf fields) (← first.toPattern source) (← second.toPattern source)

private def PairTree.componentsOf (whole : Core.Term) :
    PairTree Lean.Name → List (Lean.Name × Core.Term)
  | .leaf name => [(name, whole)]
  | .pair fields first second =>
    first.componentsOf (pairComponentOf fields whole `fst 0) ++
      second.componentsOf (pairComponentOf fields whole `snd 1)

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
private def matchPair? (rules : List Translation.Rule) (fuel : Nat) (expression : Lean.Expr) :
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

/-- Tells whether an expression is a carrier projection of a local variable. -/
private def isLocalCarrierProjection (expression : Lean.Expr) : Lean.MetaM Bool := do
  match expression.consumeMData with
  | .proj _ _ (.fvar _) => return true
  | e =>
    let .const name _ := e.getAppFn | return false
    let environment ← Lean.getEnv
    let some info := environment.getProjectionFnInfo? name | return false
    unless (ExportTypeScript.exportsOf environment).any fun declared ↦
        ExportTypeScript.labels environment declared.declaration name.getPrefix do
      return false
    return (e.getAppArgs.toList.drop info.numParams).map Lean.Expr.consumeMData matches [.fvar _]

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
private def toCoreBinder (context : TermContext) (alone : Bool) (source : Lean.Expr)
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
a structure by its constructor, or none where the value has no such expression, as a float or a
rational number that is no integer. -/
private partial def expressionOf? (type : Lean.Expr) : Core.Value → OptionT Lean.MetaM Lean.Expr
  | .natural value | .integer _ (.ofNat value) => Lean.Meta.mkNumeral type value
  | .integer _ (.negSucc value) => do
    Lean.Meta.mkAppM ``Neg.neg #[← Lean.Meta.mkNumeral type (value + 1)]
  | .rational numerator 1 => expressionOf? type (.integer .integer numerator)
  | .float value => do
    guard (value.toBits == 0)
    Lean.Meta.mkNumeral type 0
  | .boolean value => pure (Lean.toExpr value)
  | .character value =>
    pure (Lean.mkApp (Lean.mkConst ``Char.ofNat) (Lean.mkRawNatLit value.toNat))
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

/-- Reads trailing arguments of an application in positional chunks, eta-expanding partial calls. -/
private def applyExtra (context : TermContext) (fuel : Nat) (expected : Option Lean.Expr)
    (cap : Nat) (head : Lean.Expr) (headTerm : Core.Term) (extra : List Lean.Expr) :
    Lean.MetaM Core.Term := do
  match fuel, extra with
  | 0, _ => refuse (.fuel head)
  | _, [] => return headTerm
  | fuel + 1, extra =>
    let headType ← Lean.Meta.inferType head
    let chunkArity := max 1 (← arityOf context.rules 64 headType)
    if extra.length < chunkArity then
      let applied := Lean.mkAppN head extra.toArray
      let expanded ← etaExpand context.rules (← Lean.Meta.inferType applied) applied
        (chunkArity - extra.length)
      return ← termOf context fuel expected expanded cap
    let chunk := extra.take chunkArity
    let parameters ← parameterAritiesOf context.rules 64 headType
    let terms ← ((chunk.zip (← domainsOf chunk headType))).zipIdx.mapM
      fun ((argument, domain), index) ↦
        termOf context fuel domain argument ((parameters[index]?.map (·.2)).getD 0)
    let applied := Lean.mkAppN head chunk.toArray
    applyExtra context fuel expected cap applied (.call headTerm terms) (extra.drop chunkArity)

/-- Folds leading pair destructuring matches on any binder of the stage into its pattern, then
translates the lambda body and codomain type on demand. -/
private def finishLambda (context : TermContext) (fuel : Nat) (expected : Option Lean.Expr)
    (fvars : List Lean.FVarId) (binders : List PendingBinder) (expression source : Lean.Expr) :
    Lean.MetaM Core.Term := do
  match fuel with
  | 0 => refuse (.fuel source)
  | fuel + 1 =>
    let pair ← matchPair? context.rules fuel expression
    if let some (.fvar id, leaves, count, alternative) := pair then
      if binders.any fun binder ↦ binder.fvar == id && binder.pair.isNone then
        let folded ← Lean.Meta.lambdaBoundedTelescope alternative count fun components inner ↦ do
          let some components := components.mapM (·.fvarId?) | return none
          unless components.size == count do return none
          if inner.containsFVar id then return none
          let pattern := leaves.named (← components.mapM (·.getUserName))
          let updated := binders.map fun binder ↦
            if binder.fvar == id then { binder with pair := some pattern } else binder
          return some (← finishLambda context fuel expected (components.toList ++ fvars) updated
            inner source)
        if let some term := folded then return term
    let body ← termOf context fuel expected expression
    let codomain ← match expected.filter fun type ↦ fvars.all (!type.containsFVar ·) with
      | some type => context.typeOf type
      | none => pure none
    let ordered := binders.reverse
    let alone := ordered.length == 1
    return .lambda (← ordered.mapM (toCoreBinder context alone source)) body codomain

/-- Peels {lit}`remaining` binders of one positional function stage, eta-expanding a short body. -/
private def translateLambda (context : TermContext) (fuel remaining : Nat)
    (expected : Option Lean.Expr) (fvars : List Lean.FVarId) (binders : List PendingBinder)
    (expression source : Lean.Expr) : Lean.MetaM Core.Term := do
  match fuel, remaining with
  | 0, _ => refuse (.fuel source)
  | fuel + 1, 0 => finishLambda context fuel expected fvars binders expression source
  | fuel + 1, remaining + 1 =>
    match expression with
    | .lam name domain body binderInfo =>
      Lean.Meta.withLocalDecl name binderInfo domain fun parameter ↦ do
        let codomain := match ← expected.bindM (unfoldFunction? context.rules) with
          | some (.forallE _ _ result _) => some (result.instantiate1 parameter)
          | _ => none
        let id := parameter.fvarId!
        translateLambda context fuel remaining codomain (id :: fvars)
          ({ fvar := id, name, domain, used := body.hasLooseBVar 0 } :: binders)
          (body.instantiate1 parameter) source
    | _ =>
      let expanded ← etaExpand context.rules (← expected.getDM (Lean.Meta.inferType expression))
        expression (remaining + 1)
      if expanded != expression then
        translateLambda context fuel (remaining + 1) expected fvars binders expanded source
      else finishLambda context fuel expected fvars binders expression source

/-- Translates an expression of Lean directly into a term of the core at the expected type,
throwing a refusal rendered in the active local context where the expression has no core term. -/
def termOf (context : TermContext) :
    Nat → Option Lean.Expr → Lean.Expr → (cap : Nat := 0) → Lean.MetaM Core.Term
  | 0, _, expression, _ => refuse (.fuel expression)
  | fuel + 1, expected, expression, cap => do
    let rules := context.rules
    if cap > 0 && !expression.isLambda && !expression.isLet then
      let actualType ← Lean.Meta.inferType expression
      if (← arityOf rules 64 actualType) != cap then
        let expanded ← etaExpand rules (expected.getD actualType) expression cap
        if expanded != expression then return ← termOf context fuel expected expanded cap
    match expression with
    | .fvar binder => return .bound (← binder.getUserName).toString
    | .lit (.strVal value) => return .text value
    | .lit (.natVal _) => refuse (.noTestExpression expression)
    | .mdata _ annotated => termOf context fuel expected annotated cap
    | .lam .. =>
      let arity ← if cap > 0 then pure cap else do
        pure (max 1 (← arityOf rules 64 (← expected.getDM (Lean.Meta.inferType expression))))
      translateLambda context fuel arity expected [] [] expression expression
    | .letE name type value body _ =>
      if name.hasMacroScopes then refuse (.unnamedBinder expression)
      let boundValue ← termOf context fuel (some type) value
      Lean.Meta.withLetDecl name type value fun binding ↦ do
        return .bind name.toString boundValue
          (← termOf context fuel expected (body.instantiate1 binding) cap)
    | _ =>
      let function := expression.getAppFn
      let arguments := expression.getAppArgs.toList
      let callRest := fun (count : Nat) ↦ do
        let head := Lean.mkAppN function (arguments.take count).toArray
        applyExtra context fuel expected cap head (← termOf context fuel none head)
          (arguments.drop count)
      let .const name _ := function
        | if expression.isApp then callRest 0 else refuse (.noTestExpression expression)
      if let some choice ← matchLiterals? rules expression then
        return ← termOf context fuel expected choice cap
      if let some (pair, leaves, count, alternative) ← matchPair? rules fuel expression then
        let .fvar pairId := pair.consumeMData | refuse (.unboundPattern expression)
        let pairName := (← pairId.getUserName).toString
        let destructured ← Lean.Meta.lambdaBoundedTelescope alternative count
          fun components body ↦ do
            let some components := components.mapM (·.fvarId?) | return none
            unless components.size == count do return none
            let pattern := leaves.named (← components.mapM (·.getUserName))
            let inner ← termOf context fuel expected body cap
            let pieces := pattern.componentsOf (.bound pairName)
            if pieces.any (·.1.toString == pairName) then refuse (.unboundPattern expression)
            let folded ← pieces.foldrM (init := inner) fun (compName, component) acc ↦ do
              if !inner.mentions compName.toString then return acc
              if compName.hasMacroScopes then refuse (.unnamedBinder expression)
              return .bind compName.toString component acc
            return some folded
        if let some term := destructured then return term
      let information ← Lean.Meta.getFunInfoNArgs function arguments.length
      let explicit := (List.range arguments.length).map fun index ↦
        (information.paramInfo[index]?.map (·.isExplicit)).getD true
      let domain := domainOf arguments
      let rule := Translation.ruleOf? rules name arguments.length domain
      if rule.any (·.action == .unfold) then
        if let some unfolded ← Lean.Meta.unfoldDefinition? expression then
          return ← termOf context fuel expected unfolded.headBeta cap
      if rule.isNone then
        if let some prefixRule := rules.find? fun candidate ↦
            candidate.constant == name && candidate.arity < arguments.length &&
              Translation.ruleOf? rules name candidate.arity domain == some candidate then
          return ← callRest prefixRule.arity
        if let some primitiveRule := rules.find? fun candidate ↦
            candidate.constant == name && arguments.length < candidate.arity &&
              candidate.action matches .primitive _ &&
              (candidate.domain == .every || candidate.domain == domain) then
          let expanded ← etaExpand rules (← Lean.Meta.inferType expression) expression
            (primitiveRule.arity - arguments.length)
          if expanded != expression then return ← termOf context fuel expected expanded cap
      let declared ← Lean.Meta.inferType function
      let parameters ← parameterAritiesOf rules 64 declared
      let head ← if rule.isNone then headOf context.packageNamespace name expected arguments
        else pure .plain
      if head matches .function _ false then
        let missing := parameters.countP (·.1) - explicit.count true
        if explicit.contains true && missing > 0 then
          let expanded ← etaExpand rules (← Lean.Meta.inferType expression) expression missing
          return ← termOf context fuel expected expanded cap
        if arguments.length > parameters.length && !parameters.isEmpty then
          return ← callRest parameters.length
      if let .projection _ count := head then
        if arguments.length > count + 1 then return ← callRest (count + 1)
      let domains ← domainsOf arguments declared
      let mapped? : Option (Nat × List Nat × Bool) := match rule with
        | some { action := .primitive .optionMap, .. } => some (2, [3], false)
        | some { action := .primitive .monadMap, .. } | some { action := .primitive .sumMap, .. }
        | some { action := .primitive .monadicStreamMap, .. } => some (4, [5], false)
        | some { action := .primitive .monadBind, .. } => some (5, [4], true)
        | some { action := .primitive .monadMap₂, .. } => some (5, [6, 7], false)
        | _ => none
      let (arguments, domains) ← match mapped? with
        | some (functionIndex, valueIndices, binds) => do
          let codomain ← match expected with
            | some type => match ← normalizedOf rules type with
              | shape@(.app _ element) => pure (some (if binds then shape else element))
              | _ => pure none
            | none => pure none
          match arguments[functionIndex]? with
          | some fn => do
            let (fn, type) ← mappedFunctionOf rules fuel codomain
              (valueIndices.filterMap (arguments[·]?)) fn
            pure (arguments.set functionIndex fn,
              type.elim domains (domains.set functionIndex ∘ some))
          | none => pure (arguments, domains)
        | none => match rule with
          | some { action := .primitive .booleanCond, .. } =>
            let branchStart := arguments.length - 2
            let pairs ← (arguments.zip domains).zipIdx.mapM fun ((argument, dom), index) ↦ do
              if index < branchStart then return (argument, dom)
              let dependent ← match dom with
                | some (.forallE _ prop _ _) => Lean.Meta.isProp prop
                | _ => pure false
              if dependent then
                let .lam _ _ body _ := argument | refuse (.proofBranch expression)
                if body.hasLooseBVar 0 then refuse (.proofBranch expression)
                let branchDomain := expected.orElse fun _ ↦ match dom with
                  | some (.forallE _ _ codomain _) =>
                    if codomain.hasLooseBVar 0 then none else some (codomain.lowerLooseBVars 1 1)
                  | _ => none
                return (body.lowerLooseBVars 1 1, branchDomain)
              else return (argument, expected.orElse fun _ ↦ dom)
            pure (pairs.map Prod.fst, pairs.map Prod.snd)
          | some { action := .primitive .monadPure, .. } =>
            match expected with
            | some type => match ← normalizedOf rules type with
              | .app _ element => pure (arguments, domains.set 3 (some element))
              | _ => pure (arguments, domains)
            | none => pure (arguments, domains)
          | _ => pure (arguments, domains)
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
      let isCondBranch := fun (index : Nat) ↦
        rule matches some { action := .primitive .booleanCond, .. } && index + 2 ≥ arguments.length
      let translateAt := fun (index : Nat) ↦ do
        let some arg := arguments[index]? | refuse (.noTestExpression expression)
        let dom := (domains[index]?).join
        termOf context fuel dom arg
          (if isCondBranch index then cap else (parameters[index]?.map (·.2)).getD 0)
      let explicitIndices := (List.range arguments.length).filter fun index ↦
        explicit.getD index false
      let explicitArgs := explicitIndices.filterMap (arguments[·]?)
      match rule with
      | some rule =>
        match rule.action, explicitIndices with
        | .structural .pair, [firstIdx, secondIdx] => do
          let expectedFields ← match expected with
            | some type => recordFieldsOf? rules (← normalizedOf rules type)
            | none => pure none
          let fields ← match expectedFields with
            | some fields => pure (some fields)
            | none => recordFieldsOf? rules (← shapeOf rules fuel expression)
          return .pair (pairFieldsOf fields) (← translateAt firstIdx) (← translateAt secondIdx)
        | .structural .first, [pairIdx] => do
          let some pairArg := arguments[pairIdx]? | refuse (.noTestExpression expression)
          let fields ← recordFieldsOf? rules (← shapeOf rules fuel pairArg)
          return pairComponentOf fields (← translateAt pairIdx) `fst 0
        | .structural .second, [pairIdx] => do
          let some pairArg := arguments[pairIdx]? | refuse (.noTestExpression expression)
          let fields ← recordFieldsOf? rules (← shapeOf rules fuel pairArg)
          return pairComponentOf fields (← translateAt pairIdx) `snd 1
        | .structural .coercion, [fnIdx, argIdx] => do
          let some fnArg := arguments[fnIdx]? | refuse (.noTestExpression expression)
          let fnArg := fnArg.consumeMData
          let .const erased _ := fnArg.getAppFn | refuse (.noTestExpression expression)
          let erasedArgs := fnArg.getAppArgs.toList
          match Translation.ruleOf? rules erased erasedArgs.length (domainOf erasedArgs) with
          | some { action := .erase kept, .. } =>
            let some morphismArg := erasedArgs[kept]? | refuse (.noTestExpression expression)
            let erasedDomains ← domainsOf erasedArgs (← Lean.Meta.inferType fnArg.getAppFn)
            return .applyMorphism
              (← termOf context fuel (erasedDomains[kept]?).join morphismArg 0)
              (← translateAt argIdx)
          | _ => refuse (.noTestExpression expression)
        | .structural .head, [streamIdx] => do
          let some (.fvar streamId) := arguments[streamIdx]?.map Lean.Expr.consumeMData
            | refuse (.undrawnHead expression)
          let streamName := (← streamId.getUserName).toString
          if context.streams.contains streamName then return .element (.sample streamName) 0
          else refuse (.undrawnHead expression)
        | .erase kept, _ => translateAt kept
        | .structural .morphism, [fnIdx] => return .morphism (← translateAt fnIdx)
        | .structural .characterLiteral, _ =>
          match explicitArgs.map Lean.Expr.consumeMData with
          | [.lit (.natVal value)] => return .character (Char.ofNat value)
          | _ => refuse (.noTestExpression expression)
        | .structural .naturalLiteral, _ =>
          match explicitArgs.map Lean.Expr.consumeMData with
          | [.lit (.natVal value)] => return .number value
          | _ => refuse (.noTestExpression expression)
        | .structural .numeral, _ =>
          let numeral := fun (mantissa : Nat) (exponent : Int) ↦
            match domain with
            | .constant dom => match Translation.formerOf? rules dom with
              | some former => pure (Core.Term.numeral former mantissa exponent)
              | none => refuse (.noTestExpression expression)
            | _ => refuse (.noTestExpression expression)
          match explicitArgs.map Lean.Expr.consumeMData with
          | [.lit (.natVal value)] => numeral value 0
          | [.lit (.natVal mantissa), .const sign _, .lit (.natVal exponent)] =>
            numeral mantissa (if (Translation.constantsOf rules (.primitive .booleanTrue)
              ).contains sign then -exponent else exponent)
          | _ => refuse (.noTestExpression expression)
        | .structural .arrayNil, [] => return .array []
        | .structural .unitValue, [] => return .unit
        | .structural .arrayCons, [headIdx, tailIdx] => do
          let head ← translateAt headIdx
          match ← translateAt tailIdx with
          | .array elements => return .array (head :: elements)
          | _ => refuse (.noTestExpression expression)
        | .structural .functorMap, [functorIdx, morphismIdx] => do
          let some (.fvar functorId) := arguments[functorIdx]?.map Lean.Expr.consumeMData
            | refuse (.noTestExpression expression)
          return .functorMap (← functorId.getUserName).toString (← translateAt morphismIdx)
        | .primitive primitive, explicitIndices => do
          if let some reason := context.unavailable primitive then
            refuse (.unavailablePrimitive expression reason)
          match primitive, explicitIndices with
          | .rationalLiteral, _ =>
            match explicitArgs.map Lean.Expr.consumeMData with
            | [.lit (.natVal value)] => return .primitive primitive [.natural value]
            | _ => refuse (.noTestExpression expression)
          | .streamZip, [fnIdx, firstIdx, secondIdx] => do
            let some fnArg := arguments[fnIdx]? | refuse (.noTestExpression expression)
            let fnClean := fnArg.consumeMData
            let paired := match fnClean.getAppFn, fnClean.getAppArgs.size with
              | .const pair _, 2 => Translation.isStructural rules .pair pair
              | _, _ => false
            unless paired do refuse (.zipWithoutPairs expression fnArg)
            return .primitive primitive [← translateAt firstIdx, ← translateAt secondIdx]
          | .streamUnfold, [stepIdx, seedIdx] | .sequenceUnfold, [stepIdx, seedIdx] => do
            let some stepArg := arguments[stepIdx]? | refuse (.noTestExpression expression)
            let step ← translateAt stepIdx
            let seed ← translateAt seedIdx
            let fields ← match ← Lean.Meta.whnf (← shapeOf rules fuel stepArg) with
              | .forallE _ _ codomain _ =>
                if codomain.hasLooseBVars then pure none else
                match primitive, ← normalizedOf rules codomain.headBeta with
                | .sequenceUnfold, .app _ element => recordFieldsOf? rules element
                | .sequenceUnfold, _ => pure none
                | _, codomain => recordFieldsOf? rules codomain
              | _ => pure none
            match pairFieldsOf fields with
            | none => return .primitive primitive [step, seed]
            | some (first, second) =>
              let used := step.names true ++ seed.names true
              let current := Core.freshName used "state"
              let result := Core.freshName (current :: used) "step"
              let pair := Core.Term.pair none (.field (.bound result) first)
                (.field (.bound result) second)
              let paired := match primitive with
                | .sequenceUnfold => Core.Term.lambda [⟨.name current, none⟩]
                    (.primitive .optionMap
                      [.lambda [⟨.name result, none⟩] pair, .call step [.bound current]])
                | _ => .lambda [⟨.name current, none⟩]
                    (.bind result (.call step [.bound current]) pair)
              return .primitive primitive [paired, seed]
          | .streamMapAccum, _ => do
            if let some stepArg := arguments[3]? then
              let recordFields ← match ← Lean.Meta.whnf (← shapeOf rules fuel stepArg) with
                | .forallE _ _ (.forallE _ _ codomain _) _ =>
                  if codomain.hasLooseBVars then pure none
                  else recordFieldsOf? rules (← normalizedOf rules codomain.headBeta)
                | _ => pure none
              if recordFields.isSome then refuse (.recordStep expression)
            return .primitive primitive (← explicitIndices.mapM translateAt)
          | .streamMap, [fnIdx, streamIdx] | .sequenceMap, [fnIdx, streamIdx] => do
            let some fnArg := arguments[fnIdx]? | refuse (.noTestExpression expression)
            let some streamArg := arguments[streamIdx]? | refuse (.noTestExpression expression)
            let fields ← match ← shapeOf rules fuel streamArg with
              | .app _ element => recordFieldsOf? rules element
              | _ => pure none
            let fnClean := fnArg.consumeMData
            let mapped ← match fnClean.getAppFn, fnClean.getAppArgs.size with
              | .const proj _, 2 =>
                if Translation.isStructural rules .first proj then
                  pure (.lambda [⟨.name "value", none⟩]
                    (pairComponentOf fields (.bound "value") `fst 0))
                else if Translation.isStructural rules .second proj then
                  pure (.lambda [⟨.name "value", none⟩]
                    (pairComponentOf fields (.bound "value") `snd 1))
                else translateAt fnIdx
              | _, _ => translateAt fnIdx
            return .primitive primitive [mapped, ← translateAt streamIdx]
          | .arrayGet, _ => do
            -- An element of an array by its index takes the default of its type, which Lean gives
            -- beyond the end of the array, as an explicit argument after the others in place of
            -- the instance that gives it.
            match arguments with
            | [_, _, element, _, _, inhabited, _, _] =>
              let element ← Lean.instantiateMVars element
              let default ← Lean.Meta.mkAppOptM ``Inhabited.default #[element, inhabited]
              let value ← match Evaluate.literalOf (← Lean.getEnv) context.packageNamespace name
                  fuel element default with
                | .ok value => pure value
                | .error reason => refuse reason
              let some default ← (expressionOf? element value).run
                | refuse (.noValue name element)
              let kept := explicitIndices.filter (· != 5)
              let args ← kept.mapM translateAt
              return .primitive primitive (args ++ [← termOf context fuel (some element) default])
            | _ => return .primitive primitive (← explicitIndices.mapM translateAt)
          | primitive, explicitIndices =>
            return .primitive primitive (← explicitIndices.mapM translateAt)
        | _, _ => refuse (.noTestExpression expression)
      | none =>
        match head with
        | .projection field numParams => return .field (← translateAt numParams) field
        | .constructor reference names numParams => do
          let indices := (List.range names.length).map (· + numParams)
          return .construct reference none (names.zip (← indices.mapM translateAt))
        | .bundle reference names numParams => do
          let indexed := names.zipIdx.map fun ((fieldName, isType), offset) ↦
            (fieldName, isType, numParams + offset)
          let carrier ← match indexed.filter (·.2.1) with
            | [(_, _, carrierIdx)] =>
              let some carrierArg := arguments[carrierIdx]? | refuse (.unreadCarrier expression)
              if ← isLocalCarrierProjection carrierArg then pure none
              else match ← context.typeOf carrierArg with
                | some type => pure (some type)
                | none => refuse (.unreadCarrier expression)
            | _ => refuse (.unreadCarrier expression)
          let fields ← (indexed.filter (!·.2.1)).mapM fun (fieldName, _, idx) ↦
            return (fieldName, ← translateAt idx)
          return .construct reference carrier fields
        | .function reference true => return .call (.global reference []) []
        | .function reference false =>
          return .global reference (← explicitIndices.mapM translateAt)
        | .plain => refuse (.noTestExpression expression)

end

end Translator.Lean
