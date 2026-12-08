/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Term
public import Lean.Meta.Basic
public import Translation.Rule
public import Translator.Refusal.Reason

import Translator.Lean.Reify.Declaration

/-!
# Shape

The module defines what the reading of an expression of Lean into a term of the core reads off its
type and the environment: the context of the reading, the type of a term of a theorem as a target
reads it, the fields of a pair, what the environment tells of a constant, the types that an
application expects of its arguments, and the number of parameters that a type takes at once in a
target, by which the reading eta-expands an expression.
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
def refuse {α : Type} (refusal : Refusal) : Lean.MetaM α :=
  Lean.throwError refusal.render

/-- Gives the names that the fields of an object of a functor take, where the declaration of the
functor names them, by the names of the fields in the structure. -/
def recordFieldsOf? (rules : List Translation.Rule) (type : Lean.Expr) :
    Lean.MetaM (Option (List (Lean.Name × String))) := do
  return (← recordOf? rules type).map fun record ↦
    record.fields.map fun (field, name, _) ↦ (field, name)

/-- Gives the pair of field names for {lit}`fst` and {lit}`snd`, where a record names both. -/
def pairFieldsOf (fields : Option (List (Lean.Name × String))) : Option (String × String) :=
  fields.bind fun names ↦ do return (← names.lookup `fst, ← names.lookup `snd)

/-- Gives the first or the second component of a pair as a record field or a tuple element. -/
def pairComponentOf (fields : Option (List (Lean.Name × String))) (pair : Core.Term)
    (first : Bool) : Core.Term :=
  match fields.bind (·.lookup (if first then `fst else `snd)) with
  | some name => .field pair name
  | none => .element pair (if first then 0 else 1)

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
          return ← codomain.getDM (refuse (.noApplicableMorphism morphism shape))
      | [_, _, pair] =>
        let first := Translation.isStructural rules .first name
        if first || Translation.isStructural rules .second name then
          let shape ← shapeOf rules fuel pair
          if let some (_, _, component) := (← recordOf? rules shape).bind
              (·.fields.find? (·.1 == if first then `fst else `snd)) then
            return ← normalizedOf rules component
          if let .app (.app (.const product _) firstType) secondType := shape then
            if Translation.formerOf? rules product == some .product then
              return if first then firstType else secondType
          refuse (.noPair pair shape)
      | _ => pure ()
    normalizedOf rules (← Lean.instantiateMVars (← Lean.Meta.inferType expression)).headBeta

/-- Checks that a declaration lies in an imported module, or refuses. -/
def testModuleOf (name : Lean.Name) : Lean.MetaM Unit := do
  let environment ← Lean.getEnv
  let some index := environment.getModuleIdxFor? name | refuse (.noTestModule name)
  unless environment.header.moduleNames[index.toNat]? matches some (.str _ _) do
    refuse (.noTestModule name)

/-- What the environment tells of a non-rule constant head of an application. -/
inductive Head where
  /-- A constant that the environment tells nothing of. -/
  | plain
  /-- The projection of a field of a structure, after its parameters. -/
  | projection (field : String) (parameters : Nat)
  /-- The constructor of a structure of the theory, by the names of its fields. -/
  | constructor (reference : Core.Reference) (fields : List String) (parameters : Nat)
  /-- The constructor of a bundled structure, by its fields and whether each is a type. -/
  | bundle (reference : Core.Reference) (fields : List (String × Bool)) (parameters : Nat)
  /-- A function of the theory, and whether it takes no explicit parameter. -/
  | function (reference : Core.Reference) (nullary : Bool)

/-- Resolves what the environment tells of a non-rule constant at its expected type and
arguments. -/
def headOf (packageNamespace name : Lean.Name) (expected : Option Lean.Expr)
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
def domainsOf : List Lean.Expr → Lean.Expr → Lean.MetaM (List (Option Lean.Expr))
  | [], _ => return []
  | argument :: rest, type => do
    match ← Lean.Meta.whnf type with
    | .forallE _ domain body _ =>
      return some domain :: (← domainsOf rest (body.instantiate1 argument))
    | _ => return none :: rest.map fun _ ↦ none

/-- Gives the rule domain of the first argument of an application. -/
def domainOf (arguments : List Lean.Expr) : Translation.Domain :=
  match arguments.head?.map (fun (e : Lean.Expr) ↦ e.consumeMData.getAppFn) with
  | some (.const domain _) => .constant domain
  | some (.fvar _) => .parameter
  | _ => .every

/-- Rewrites a mapping or binding callback so its parameter types retain functor record shapes from
the mapped values. -/
def mappedFunctionOf (rules : List Translation.Rule) (fuel : Nat)
    (codomain : Option Lean.Expr) :
    List Lean.Expr → Lean.Expr → Lean.MetaM (Lean.Expr × Option Lean.Expr)
  | [], function => return (function, codomain)
  | value :: values, .lam binder domain body binderInfo => do
    let (body, type) ← mappedFunctionOf rules fuel codomain values body
    let domain ← match ← normalizedOf rules (← shapeOf rules fuel value).headBeta with
      | .app _ shape =>
        pure (if !domain.hasLooseBVars && (← Lean.Meta.isDefEq shape domain) then shape
          else domain)
      | _ => pure domain
    return (.lam binder domain body binderInfo, type.map (.forallE binder domain · binderInfo))
  | _, function => return (function, none)

/-- Unfolds a type head to a {lit}`forallE` where the type is a plain function type in a target. -/
def unfoldFunction? (rules : List Translation.Rule) (type : Lean.Expr) :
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
def parameterAritiesOf (rules : List Translation.Rule) :
    Nat → Lean.Expr → Lean.MetaM (List (Bool × Nat))
  | 0, _ => return []
  | fuel + 1, type => do
    let some (.forallE name domain body info) ← unfoldFunction? rules type | return []
    let arity ← arityOf rules 64 domain
    Lean.Meta.withLocalDecl name info domain fun parameter ↦ do
      return (info.isExplicit, arity) ::
        (← parameterAritiesOf rules fuel (body.instantiate1 parameter))

/-- Applies an expression to an argument, pushing the application inside a {lit}`let` binding. -/
def pushApp (expression argument : Lean.Expr) : Lean.Expr :=
  match expression with
  | .letE name type value body nonDep => .letE name type value (pushApp body argument) nonDep
  | _ => (Lean.mkApp expression argument).headBeta

/-- Eta-expands an expression by a number of explicit parameters of its type. -/
def etaExpand (rules : List Translation.Rule) (type expression : Lean.Expr) :
    Nat → Lean.MetaM Lean.Expr
  | 0 => return expression
  | count + 1 => do
    let some (.forallE name domain body _) ← unfoldFunction? rules type | return expression
    let name := if name.hasMacroScopes || name.isAnonymous then `argument else name
    Lean.Meta.withLocalDeclD ((← Lean.getLCtx).getUnusedName name) domain fun parameter ↦ do
      Lean.Meta.mkLambdaFVars #[parameter] (← etaExpand rules (body.instantiate1 parameter)
        (pushApp expression parameter) count)

end Translator.Lean
