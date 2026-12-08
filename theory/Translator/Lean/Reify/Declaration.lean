/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Meta.WHNF
public import Translator.Lean.Reify

import Translator.Lean.Evaluate

/-!
# Declaration

The module defines the reading of a declaration of the theory into a declaration of the core whose
types are trees: the kind of the declaration, its type parameters with their defaults, the fields of
its structure or of the structure that its value bundles, the object of its type lambda, the
structure that the object of a curried functor gives, the laws of a class of functors, the
signature of a function, the value of a value as the module {lit}`Evaluate` gives it, and the
instance of the class of functors that a functor takes, with the documentation that the records of
the theory give each of them.

## Implementation Notes

A category that is a parameter takes the category of types, as a target has no category but its
types and its functions, so the theory names a declaration of Mathlib as it stands and the reading
fixes the category.

A bundled structure that applies a structure that the theory labels extends the label at its
functors where every functor has a type lambda, so the reading of the extension is an attempt,
which a failure leaves out rather than refuses. Its root is the label itself, which needs no type
lambda, and a bundled structure whose structure no other declaration labels is its own root, which
takes the comments of a primitive constructor and of a guard.

A value is reduced by the kernel of Lean rather than computed by the compiler, so the reading holds
the value that the kernel checks every theorem of the value against. A value that the rules give an
equation is reduced from the right side of the equation, a closed term that the kernel has checked
the declaration equal to, which takes it milliseconds where the declaration takes it seconds.
-/

public section

namespace Translator.Lean

open Falkara

/-- Gives the type of the functors on types that a curried functor gives, a functor from types or
from their opposite into the functors on types, such as {lit}`Type u ⥤ Type u ⥤ Type u`, where the
type is the type of one. -/
def curriedTargetOf? (rules : List Translation.Rule) (type : Lean.Expr) : Option Lean.Expr :=
  match type.getAppArgs with
  | #[source, _, target, _] =>
    let fromTypes := match source with
      | .sort _ => true
      | .app (.const opposite _) (.sort _) => Translation.isStructural rules .opposite opposite
      | _ => false
    if isApplicationOf rules .functor type && fromTypes && isFunctorType rules target then
      some target
    else none
  | _ => none

/-- Runs a computation on the object of a curried functor at a type parameter, the functor on types
that the curried functor gives, with the parameter named as the command {lit}`export_typescript` of
the declaration names it or else as the definition of the curried functor names its object, and
with the parameter taken by {lit}`Opposite.op` where the curried functor maps the opposite of the
types, given the declaration and the type of the curried functor, or refuses where the definition
names no object. -/
def curriedObjectOf {m : Type → Type} [Monad m] [MonadControlT Lean.MetaM m]
    [MonadLiftT Lean.MetaM m] {α : Type} (rules : List Translation.Rule) (declaration : Lean.Name)
    (functor functorType : Lean.Expr) (computation : Lean.Expr → Lean.Expr → m α) : m α := do
  let (.const _ levels, some source) := (functorType.getAppFn, functorType.getAppArgs[0]?)
    | monadLift (Lean.throwError (Refusal.render (.noFunctorType functorType)) : Lean.MetaM α)
  let objectConstant ← monadLift (structuralConstantOf rules .functorObject)
  let object := Lean.mkAppN (.const objectConstant levels) (functorType.getAppArgs ++ #[functor])
  -- The definition gives the object as a function, whose binder names the object.
  let .lam binder .. ← monadLift (Lean.Meta.whnfD object : Lean.MetaM Lean.Expr)
    | monadLift (Lean.throwError (Refusal.render (.noObject functor)) : Lean.MetaM α)
  let environment ← monadLift (Lean.getEnv : Lean.MetaM Lean.Environment)
  let name := match ExportTypeScript.nameOf? environment declaration binder with
    | some parameter => .mkSimple parameter
    | none => binder
  -- An object of the opposite of the types is a type, which the object of the opposite that it
  -- gives takes into the opposite.
  match source with
  | .app (.const opposite oppositeLevels) type =>
    if Translation.isStructural rules .opposite opposite then
      let toOpposite ← monadLift (structuralConstantOf rules .toOpposite)
      Lean.Meta.withLocalDeclD name type fun parameter ↦
        computation parameter
          (Lean.mkApp object (Lean.mkApp2 (.const toOpposite oppositeLevels) type parameter))
    else
      Lean.Meta.withLocalDeclD name source fun parameter ↦
        computation parameter (Lean.mkApp object parameter)
  | _ =>
    Lean.Meta.withLocalDeclD name source fun parameter ↦
      computation parameter (Lean.mkApp object parameter)

/-- Runs a computation on the fields of the type of the functors on types, with a local functor in
place of the action of the functor on types, named as the command {lit}`export_typescript` names
the field {lit}`obj` or else as the field, and the type of every other field that is no proof, as
{name}`normalizedOf` reads it, and the statement of every field that is an axiom, given the type of
the functors. -/
def functorFieldsOf {m : Type → Type} [Monad m] [MonadControlT Lean.MetaM m]
    [MonadLiftT Lean.MetaM m] {α : Type} (rules : List Translation.Rule) (functorType : Lean.Expr)
    (computation : Lean.Expr → List (Lean.Name × Lean.Expr) → List (Lean.Name × Lean.Expr) →
      m α) : m α := do
  let .const structureName _ := functorType.getAppFn
    | monadLift (Lean.throwError (Refusal.render (.noFunctorType functorType)) : Lean.MetaM α)
  -- The type lambda stands for the action of the functor on types, the field `obj`.
  let name := Lean.Name.mkSimple (← monadLift (fieldNameOf structureName `obj : Lean.MetaM String))
  Lean.Meta.withLocalDeclD name functorType fun functor ↦ do
    let (fields, axioms) ← monadLift (do
      let names := Lean.getStructureFieldsFlattened (← Lean.getEnv) structureName
        (includeSubobjectFields := false)
      let typed ← names.toList.mapM fun field ↦ do
        return (field, ← Lean.Meta.inferType (← Lean.Meta.mkProjection functor field))
      -- An axiom has no value in a target, and the action on types is the functor itself.
      let axioms ← typed.filterM fun (_, fieldType) ↦ Lean.Meta.isProp fieldType
      let fields ← typed.filterMapM fun (field, fieldType) ↦ do
        if ← Lean.Meta.isProp fieldType then return none
        if let .forallE _ (.sort _) (.sort _) _ := fieldType then return none
        return some (field, ← normalizedOf rules fieldType)
      return (fields, axioms) :
        Lean.MetaM (List (Lean.Name × Lean.Expr) × List (Lean.Name × Lean.Expr)))
    computation functor fields axioms

/-- A kind of declaration of the theory, which a target writes in a form of its own. -/
inductive DeclarationKind where
  /-- A structure of data. -/
  | dataStructure
  /-- A structure that takes type parameters or a field of a type other than data. -/
  | structure
  /-- A refinement of a type by a condition. -/
  | refinement (base : Lean.Expr) (condition : Lean.Name)
  /-- A bundled structure, a type whose value applies a structure with a field whose value is a
  type, such as {lit}`Endofunctor.Coalgebra (𝟭 (Type u))`. -/
  | bundled
  /-- A type, a declaration whose value is a type. -/
  | type
  /-- A functor on types, such as {lit}`Limits.Types.binaryProductFunctor.obj B`. -/
  | functor
  /-- A curried functor, a functor from types into the functors on types, such as
  {lit}`Limits.Types.binaryProductFunctor`. -/
  | curriedFunctor
  /-- A class of functors, a type whose value is the type of the functors on types, such as
  {lit}`CategoryTheory.Functor (Type u) (Type u)`. -/
  | functorClass
  /-- A type constructor, a declaration whose value is a function from types to types, such as the
  monad {lit}`ReaderT R (Except E)`. -/
  | typeConstructor
  /-- A function, a declaration that takes parameters beyond its type parameters, or type
  parameters alone where its type is no function, such as the identity machine of every type of
  values, which a target writes as a function without parameters, as a constant of a target takes
  no type parameters. -/
  | function
  /-- A value, a declaration that takes no parameters. -/
  | value

/-- Gives the kind of a declaration of the theory. -/
def kindOf (name : Lean.Name) : Lean.MetaM DeclarationKind := do
  let rules ← rulesOf
  if Lean.isStructure (← Lean.getEnv) name then
    return if ← isData rules unfoldingDepth name then .dataStructure else .structure
  if let some (base, condition) ← refinementOf name then return .refinement base condition
  parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
      match rest with
      | .sort _ =>
        if let some value := value then
          if isFunctorType rules value then return .functorClass
          if (← bundledOf value).isSome then return .bundled
        return .type
      | .forallE .. =>
        return if isTypeConstructorType rest && value.isSome then .typeConstructor else .function
      | _ =>
        if isFunctorType rules rest then return .functor
        if (curriedTargetOf? rules rest).isSome then return .curriedFunctor
        return if parameters.isEmpty then .value else .function

/-- Gives the declaration that labels a structure, other than a given declaration, where the theory
gives one a counterpart, such as {lit}`Coalgebra` for
{lit}`CategoryTheory.Endofunctor.Coalgebra`. -/
def labelOf? (name structureName : Lean.Name) : Lean.MetaM (Option Lean.Name) := do
  let environment ← Lean.getEnv
  return ((ExportTypeScript.exportsOf environment).map (·.declaration)).find? fun declaration ↦
    declaration != name && ExportTypeScript.labels environment declaration structureName

/-- Gives the root of a bundled structure, whose primitive constructor builds every value of it: the
declaration that labels the structure that its value applies, other than the bundled structure
itself, such as {lit}`Coalgebra` for a Mealy machine, and the bundled structure itself where no
other declaration labels the structure. -/
def rootOf (name : Lean.Name) : Lean.MetaM Lean.Name := do
  parametersOf (← rulesOf) (← Lean.getConstInfo name) fun _ _ value ↦ do
    let some value := value | return name
    let some structureName ← bundledOf value | return name
    return (← labelOf? name structureName).getD name

/-- Gives the class of functors, the declaration whose value is the type of the functors on types,
where the theory gives one a counterpart. -/
def functorClassOf : Lean.MetaM (Option Lean.Name) := do
  let declarations := (ExportTypeScript.exportsOf (← Lean.getEnv)).map (·.declaration)
  declarations.findM? fun name ↦ return (← kindOf name) matches .functorClass

/-- Gives the arguments of an application at the type parameters of its function, the binders over
a type or over a functor on types, leaving out every category and its instance, such as {lit}`F`
and {lit}`G` of {lit}`Functor.comp (Type u) _ (Type u) _ (Type u) _ F G`. -/
def typeArgumentsOf (rules : List Translation.Rule) (function : Lean.Expr)
    (arguments : List Lean.Expr) : Lean.MetaM (List Lean.Expr) := do
  loop (← Lean.Meta.inferType function) arguments
where
  /-- Takes the binders of the type of the function and the arguments one at a time. -/
  loop (type : Lean.Expr) : List Lean.Expr → Lean.MetaM (List Lean.Expr)
    | [] => return []
    | argument :: rest => do
      let .forallE _ domain body binderInfo ← Lean.Meta.whnf type | return []
      let next := body.instantiate1 argument
      -- A category is a binder over a type that the next binder, an instance of the class of the
      -- categories, takes.
      let isCategory := domain.isSort && match next with
        | .forallE _ (.app (.const categoryClass _) category) _ .instImplicit =>
          Translation.isStructural rules .category categoryClass && category == argument
        | _ => false
      let kept ← loop next rest
      return if !isCategory && binderInfo != .instImplicit && isParameterType rules domain then
          argument :: kept
        else kept

/-- Runs a computation on a function type of the theory whose parameters include bundled
structures, with a type parameter in place of every field whose value is a type of every such
parameter, named as the command {lit}`export_typescript` names the field, and after its binder as
well where several parameters bundle types, such as {lit}`FirstState`, and the function type with
the type of every such parameter applied to its type parameters, as a target writes it, and every
projection of such a field replaced by its type parameter, such as
{lit}`(coalgebra : StreamCoalgebra Output) → (state : State) → Stream' Output` with the type
parameter {lit}`State` for
{lit}`(coalgebra : StreamCoalgebra Output) → (state : coalgebra.V) → Stream' Output`. -/
def unbundledOf {m : Type → Type} [Monad m] [MonadControlT Lean.MetaM m]
    [MonadLiftT Lean.MetaM m] {α : Type} (type : Lean.Expr) (value : Option Lean.Expr)
    (computation : List Lean.Expr → Lean.Expr → m α) : m α :=
  Lean.Meta.forallTelescope type fun binders body ↦ do
    let bundled ← monadLift (binders.toList.filterMapM fun binder ↦ do
      -- A kind of system names the structure through its abbreviation, which the check unfolds.
      let some structureName ← bundledOf (← Lean.Meta.whnfR (← Lean.Meta.inferType binder))
        | return none
      let fields ← (Lean.getStructureFields (← Lean.getEnv) structureName).toList.filterM
        fun field ↦ do
          return (← Lean.Meta.whnfR (← Lean.Meta.inferType
            (← Lean.Meta.mkProjection binder field))).isSort
      return some (binder, structureName, fields) :
        Lean.MetaM (List (Lean.Expr × Lean.Name × List Lean.Name)))
    withFields binders body (bundled.length > 1) (bundled.flatMap
      fun (binder, structureName, fields) ↦ fields.map fun field ↦ (binder, structureName, field))
      []
where
  /-- Takes the fields whose values are types one at a time, each with a type parameter, named
  after its binder as well where several parameters bundle types, such as {lit}`FirstState` and
  {lit}`SecondState`, and then rebuilds the function type with the type parameters in place of
  their projections, and with the result applied to the types that its definition gives its fields
  whose values are types, where the result is a bundled structure, such as
  {lit}`[FirstState, SecondState]` for two machines in series. -/
  withFields (binders : Array Lean.Expr) (body : Lean.Expr) (several : Bool) :
      List (Lean.Expr × Lean.Name × Lean.Name) → List (Lean.Expr × Lean.Name × Lean.Expr) → m α
    | [], parameters => do
      let environment ← monadLift (Lean.getEnv : Lean.MetaM Lean.Environment)
      -- A projection takes the form of an application of its function or, once reduced, of a
      -- projection by index.
      let replaced := fun (expression : Lean.Expr) ↦ expression.replace fun part ↦
        parameters.findSome? fun (binder, projection, parameter) ↦
          match part with
          | .proj structureName index projected =>
            if projected == binder &&
                (Lean.getStructureFields environment structureName)[index]?.map
                  (structureName ++ ·) == some projection then some parameter
            else none
          | _ =>
            if part.isAppOf projection && part.getAppArgs.back? == some binder then some parameter
            else none
      -- A result that is a bundled structure takes the types that the definition gives its fields
      -- whose values are types, such as the state space of a machine it maps.
      -- The field is taken out of the structure that the definition builds and reduced no
      -- further, so that a type the definition names, such as a board, keeps its name.
      let carriers ← monadLift (do
        let some value := value | return #[]
        let some structureName ← bundledOf (← Lean.Meta.whnfR body) | return #[]
        let result := Lean.mkAppN value binders
        let fields := Lean.getStructureFields (← Lean.getEnv) structureName
        (fields.zipIdx).filterMapM fun (field, index) ↦ do
          let projection ← Lean.Meta.mkProjection result field
          unless (← Lean.Meta.whnfR (← Lean.Meta.inferType projection)).isSort do return none
          return some (← Lean.Meta.whnfCore (.proj structureName index result.headBeta)) :
          Lean.MetaM (Array Lean.Expr))
      let rebuilt ← monadLift (binders.foldrM
        (init := Lean.mkAppN (replaced body) (carriers.map replaced)) fun binder rest ↦ do
          let .fvar binderId := binder | Lean.throwError (Refusal.render (.noBinder binder))
          let declaration ← binderId.getDecl
          let applied := (parameters.filter (·.1 == binder)).map (·.2.2)
          return .forallE declaration.userName
            (Lean.mkAppN (replaced declaration.type) applied.toArray) (rest.abstract #[binder])
            declaration.binderInfo : Lean.MetaM Lean.Expr)
      computation (parameters.map (·.2.2)) rebuilt
    | (binder, structureName, field) :: rest, parameters => do
      let fieldName ← monadLift (fieldNameOf structureName field : Lean.MetaM String)
      let binderName ← monadLift (binderNameOf binder)
      let name := Lean.Name.mkSimple
        (if several then s!"{binderName.capitalize}{fieldName}" else fieldName)
      let fieldType ← monadLift (do
        Lean.Meta.inferType (← Lean.Meta.mkProjection binder field) : Lean.MetaM Lean.Expr)
      Lean.Meta.withLocalDeclD name fieldType fun parameter ↦
        withFields binders body several rest
          (parameters ++ [(binder, structureName ++ field, parameter)])

/-- Gives the type parameters of a declaration in the order a target takes them, every parameter
without a default value first, then the parameters that follow them, such as the state space of a
kind of system, and then every parameter with a default value, as a target takes a type parameter
with a default value after every other one. -/
def orderedOf (parameters following : List Lean.Expr) : Lean.MetaM (List Lean.Expr) := do
  let defaulted ← parameters.filterM fun parameter ↦ return (← defaultOf? parameter).isSome
  return parameters.filter (!defaulted.contains ·) ++ following ++ defaulted

/-- Gives the tree of the type parameter that a binder binds, by its name, its kind, and the tree of
its default value, where it takes one. -/
def typeParameterOf (context : Reify.Context) (parameter : Lean.Expr) :
    Lean.MetaM (Core.TypeParameter Tree) := do
  let type ← Lean.Meta.inferType parameter
  let default ← (← defaultOf? parameter).mapM fun default ↦ reify context (fuelOf default) default
  return {
    name := ← binderNameOf parameter
    kind := if isFunctorType context.rules type.cleanupAnnotations then .functor
      else if isTypeConstructorType type then .constructor
      else .type
    default }

/-- Gives the tree of a functor on types at the position of a type lambda: a functor that is a
parameter, an object of a curried functor that the theory gives a counterpart, the functor of a type
constructor as the type constructor, and an application of a functor that the theory gives a
counterpart to its type arguments, or refuses where the fuel runs out. -/
def reifyFunctor (context : Reify.Context) : Nat → Lean.Expr → Lean.MetaM Tree
  | 0, functor => Lean.throwError (Refusal.render (.fuel functor))
  | fuel + 1, functor => do
    let environment ← Lean.getEnv
    let rules := context.rules
    match functor.getAppFn, functor.getAppArgs with
    | .fvar _, #[] => reify context fuel functor
    | .const name _, arguments =>
      if let #[_, _, _, _, curried, object] := arguments then
        if Translation.isStructural rules .functorObject name then
          let .const curriedName _ := curried.getAppFn | return .other functor
          unless ExportTypeScript.isExported environment curriedName do
            return .constant curriedName [] functor
          -- An object of the opposite of the types is a type that the object of the opposite
          -- takes into the opposite.
          let object := match object with
            | .app (.app (.const toOpposite _) _) inner =>
              if Translation.isStructural rules .toOpposite toOpposite then inner else object
            | object => object
          return .declared (← declarationReferenceOf context.packageNamespace curriedName) false
            [.mk (← reify context fuel object) false .required []] functor
      if Translation.isStructural rules .typeFunctor name then
        -- The functor of a type constructor takes the type lambda of the type constructor.
        let some constructor := arguments[0]? | return .other functor
        return ← reify context fuel constructor
      unless ExportTypeScript.isExported environment name do
        return .constant name [] functor
      let typed ← (← typeArgumentsOf rules functor.getAppFn arguments.toList).mapM
        fun argument ↦ do
          let argumentType ← Lean.Meta.inferType argument
          if isFunctorType rules argumentType then
            return DeclaredArgument.mk (← reifyFunctor context fuel argument) true .required []
          return .mk (← reify context fuel argument) (isTypeConstructorType argumentType)
            .required []
      return .declared (← declarationReferenceOf context.packageNamespace name) false typed functor
    | _, _ => return .other functor

/-- Gives the tree of a morphism of an axiom of a functor: a variable by its name, an identity, a
composite, and the action of the functor on a morphism, or refuses with the reason where the
morphism has none or the fuel runs out. -/
def morphismOf (context : Reify.Context) (functor : Lean.Expr) :
    Nat → Lean.Expr → Lean.MetaM (Core.Morphism Tree)
  | 0, morphism => Lean.throwError (Refusal.render (.fuel morphism))
  | fuel + 1, morphism => do
    let rules := context.rules
    match morphism.getAppFn, morphism.getAppArgs with
    | .fvar parameter, #[] => return .parameter (← parameter.getUserName).toString
    | .const name _, #[_, _, object] =>
      unless Translation.isStructural rules .identityMorphism name do
        Lean.throwError (Refusal.render (.noMorphism morphism))
      return .identity (← reify context (fuelOf object) (← normalizedOf rules object))
    | .const name _, #[_, _, _, _, _, first, second] =>
      unless Translation.isStructural rules .composition name do
        Lean.throwError (Refusal.render (.noMorphism morphism))
      return .compose (← morphismOf context functor fuel first)
        (← morphismOf context functor fuel second)
    | .const name _, #[_, _, _, _, mapped, domain, codomain, inner] =>
      unless Translation.isStructural rules .functorMap name && mapped == functor do
        Lean.throwError (Refusal.render (.noMorphism morphism))
      return .map (← reify context (fuelOf domain) domain)
        (← reify context (fuelOf codomain) codomain) (← morphismOf context functor fuel inner)
    | _, _ => Lean.throwError (Refusal.render (.noMorphism morphism))

/-- Gives the tree of a law of a class of functors from the statement of an axiom, an equality of
two morphisms under its variables, the types as type variables and every other variable as a
parameter, with the object of the functor at which the law compares two values, or refuses with
the reason where the statement is no such equality. -/
def lawOf (context : Reify.Context) (structureName : Lean.Name) (functor : Lean.Expr)
    (field : Lean.Name) (statement : Lean.Expr) : Lean.MetaM (Core.Law Tree) := do
  let environment ← Lean.getEnv
  let documentation ← match Source.fieldCommentOf environment structureName field with
    | .ok documentation => pure documentation
    | .error refusal => Lean.throwError refusal.render
  let name ← fieldNameOf structureName field
  loop documentation name statement.getForallArity statement [] []
where
  /-- Takes the variables of the axiom one at a time, with at most as many steps as the axiom has
  variables. -/
  loop (documentation : Core.Documentation) (name : String) (remaining : Nat)
      (statement : Lean.Expr) (typeParameters : List String)
      (parameters : List (String × Tree)) : Lean.MetaM (Core.Law Tree) := do
    match remaining, statement with
    | remaining + 1, .forallE binder domain body binderInfo =>
      Lean.Meta.withLocalDecl binder binderInfo domain fun bound ↦ do
        if domain.isSort then
          loop documentation name remaining (body.instantiate1 bound)
            (typeParameters ++ [binder.toString]) parameters
        else
          let normalized ← normalizedOf context.rules domain
          loop documentation name remaining (body.instantiate1 bound) typeParameters
            (parameters ++ [(binder.toString, ← reify context (fuelOf normalized) normalized)])
    | _, _ =>
      let .app (.app (.app (.const ``Eq _) morphismType) left) right := statement
        | Lean.throwError (Refusal.render (.noEquality statement))
      let #[_, _, source, target] := morphismType.getAppArgs
        | Lean.throwError (Refusal.render (.noMorphismEquality statement))
      -- Two morphisms are equal where they give one value at every value of their source.
      let equivalence ←
        match ← parameterObjectOf context.rules (← normalizedOf context.rules target) with
        | some (_, object) => some <$> reify context (fuelOf object) object
        | none => pure none
      let normalizedSource ← normalizedOf context.rules source
      return {
        name
        documentation
        typeParameters
        parameters
        domain := ← reify context (fuelOf normalizedSource) normalizedSource
        equivalence
        left := ← morphismOf context functor unfoldingDepth left
        right := ← morphismOf context functor unfoldingDepth right }

/-- Gives the documentation that a reading of the records gives, or refuses with its reason. -/
def documentationOf (reading : Except Refusal Core.Documentation) :
    Lean.MetaM Core.Documentation := do
  match reading with
  | .ok documentation => return documentation
  | .error refusal => Lean.throwError refusal.render

/-- Gives the record of the structure that the object of a curried functor gives, where the
declaration of the functor names its fields and the command {lit}`export_typescript` gives the
structure a clause, with the name of the clause, its documentation, a type parameter for every
argument of the structure, named after the field whose type it is, its fields, and the trees of its
arguments, or refuses with the reason where a field takes no argument of the structure as its type
or a comment is missing. -/
def curriedRecordOf (context : Reify.Context) (name : Lean.Name) (object : Lean.Expr) :
    Lean.MetaM (Option (Core.Record Tree)) := do
  let environment ← Lean.getEnv
  let some record ← recordOf? context.rules object | return none
  let structureName := record.structureName
  let declaration := record.declaration
  let some clause := ExportTypeScript.clauseOf? environment declaration structureName
    | return none
  -- Every argument of the structure takes the name of the field whose type it is.
  let parameterNames := record.arguments.toList.map fun argument ↦
    (record.fields.find? (·.2.2 == argument)).map (·.2.1.capitalize)
  unless parameterNames.all Option.isSome do
    Lean.throwError (Refusal.render (.unnamedFieldType name structureName))
  let fields ← record.fields.mapM fun (field, fieldName, fieldType) ↦ do
    let some comment := (ExportTypeScript.clauseOf? environment declaration field).bind (·.comment)
      | Lean.throwError (Refusal.render (.noClauseFieldComment field structureName declaration))
    let documentation := Source.documentationOf environment comment (structureName ++ field)
    let parameter := (record.arguments.toList.zip parameterNames).findSome? fun
      (argument, parameterName) ↦ if argument == fieldType then parameterName else none
    return (fieldName, documentation, parameter.getD "")
  let some comment := clause.comment
    | Lean.throwError (Refusal.render (.noClauseComment structureName declaration))
  let documentation := Source.documentationOf environment comment structureName
  let arguments ← record.arguments.toList.mapM fun argument ↦
    reify context (fuelOf argument) argument
  return some {
    name := clause.name
    documentation
    parameters := parameterNames.filterMap id
    fields
    arguments }

/-- Gives the readings of a function of the theory whose type takes a monad as a type parameter, a
binder over type constructors that an instance of a class constrains, such as {lit}`[Monad m]`,
each a declaration and the monad that it is written at: the function itself at the monad as a type
parameter, by the name that the parameter takes, where its value applies no operation of the monad,
neither itself nor through a function of the theory that it applies at the monad, as far as the
fuel reaches, and otherwise the function at the identity monad and at the monad of Effect, with the
type parameters {lit}`E` and {lit}`R` of the failures and the requirements of Effect as its leading
binders, each with every instance on the monad that Lean synthesizes at it, or the function at the
identity monad alone, where the reading takes the identity monad alone, as the palette of the
editor does. A run of a system in a monad, a function that gives a stream or a resumption in the
monad, is read at the monad of Effect alone, and not at all where the reading takes the identity
monad alone. Gives none where the function takes no monad, and refuses where Lean synthesizes no
instance or the theory gives the monad of Effect no counterpart. -/
def functionMonadsOf (rules : List Translation.Rule) (information : Lean.ConstantInfo)
    (identityAlone : Bool := false) (fuel : Nat := unfoldingDepth) :
    Lean.MetaM (Option (List (Lean.ConstantInfo × Core.FunctionMonad))) := do
  let .defnInfo definition := information | return none
  Lean.Meta.forallTelescope definition.type fun binders body ↦ do
    -- The monad is a binder over type constructors that a later instance constrains.
    let constrainedOf := fun (binder : Lean.Expr) ↦ binders.filterM fun other ↦ do
      return (← other.fvarId!.getBinderInfo) == .instImplicit &&
        binder.occurs (← Lean.Meta.inferType other)
    let some monad ← binders.findM? fun binder ↦ do
        return isTypeConstructorType (← Lean.Meta.inferType binder) &&
          !(← constrainedOf binder).isEmpty
      | return none
    let constraints ← constrainedOf monad
    let .forallE _ (.sort (.succ level)) _ _ := (← Lean.Meta.inferType monad).cleanupAnnotations
      | return none
    let value := definition.value.beta binders
    -- An operation of the monad applies a constant whose rule holds at a parameter to the monad.
    let applies := (value.find? fun expression ↦
      match expression.getAppFn, expression.getAppArgs[0]? with
      | .const constant _, some first =>
        first == monad && (Translation.ruleOf? rules constant expression.getAppNumArgs
          .parameter).any (·.domain == .parameter)
      | _, _ => false).isSome
    -- A function of the theory that the value applies at the monad applies an operation of the
    -- monad where a target writes it at the identity monad, such as the machine of a function for
    -- the identity machine.
    let applies ← match applies, fuel with
      | false, fuel + 1 =>
        (value.getUsedConstants.toList.filter (· != information.name)).anyM fun constant ↦ do
          unless (value.find? fun expression ↦
              expression.isAppOf constant && expression.getAppArgs.contains monad).isSome do
            return false
          let some callee := (← Lean.getEnv).find? constant | return false
          return (← functionMonadsOf rules callee false fuel).any
            (·.any (·.2 matches .identity))
      | applies, _ => pure applies
    -- A run of a system in a monad gives a stream or a resumption in the monad, which a target
    -- writes at the monad of Effect alone, as the identity monad runs a system by its behavior or
    -- its channel.
    let run := (body.find? fun expression ↦ match expression.getAppFn with
      | .const constant _ =>
        Translation.formerOf? rules constant == some .monadicStream ||
          Translation.formerOf? rules constant == some .monadicResumption
      | _ => false).isSome
    if !applies && !run && !identityAlone then
      let binderName ← binderNameOf monad
      let name := (ExportTypeScript.nameOf? (← Lean.getEnv) information.name
        (.mkSimple binderName)).getD binderName
      return some [(information, .parameter name)]
    let kept := binders.filter fun binder ↦ binder != monad && !constraints.contains binder
    -- The declaration at a monad, every instance on the monad synthesized at it, before the
    -- channels that it takes as its leading binders.
    let atMonad := fun (monadValue : Lean.Expr) (channels : Array Lean.Expr) ↦ do
      let instances ← constraints.foldlM (init := #[]) fun instances constraint ↦ do
        let constraintType := (← Lean.Meta.inferType constraint).replaceFVars
          (#[monad] ++ constraints.take instances.size) (#[monadValue] ++ instances)
        let some found ← Lean.Meta.synthInstance? constraintType
          | Lean.throwError (Refusal.render (.noMonadInstance information.name constraintType))
        return instances.push found
      let replace := fun (expression : Lean.Expr) ↦
        expression.replaceFVars (#[monad] ++ constraints) (#[monadValue] ++ instances)
      let type ← Lean.Meta.mkForallFVars channels
        (replace (← Lean.Meta.mkForallFVars kept body))
      let atValue ← Lean.Meta.mkLambdaFVars channels
        (replace (← Lean.Meta.mkLambdaFVars kept value))
      return Lean.ConstantInfo.defnInfo
        { definition with
          type := ← Lean.instantiateMVars type, value := ← Lean.instantiateMVars atValue }
    let some identity := (Translation.constantsOf rules (.type .identity)).head?
      | Lean.throwError (Refusal.render (.missingRule "identity"))
    let identityReading ← atMonad (Lean.mkConst identity [level]) #[]
    if identityAlone then return some (if run then [] else [(identityReading, .identity)])
    let some effect ← effectLabelOf? rules
      | Lean.throwError (Refusal.render (.noEffectMonad information.name))
    let effectReading ← Lean.Meta.withLocalDecl `E .implicit (.sort (.succ level)) fun failure ↦
      Lean.Meta.withLocalDecl `R .implicit (.sort (.succ level)) fun requirements ↦
        atMonad (Lean.mkApp2 (Lean.mkConst effect [level]) failure requirements)
          #[failure, requirements]
    if run then return some [(effectReading, .computation "E" "R")]
    return some [(identityReading, .identity), (effectReading, .computation "E" "R")]

/-- Gives the trees of the declarations of the core that a declaration of the theory takes, where
the theory gives it a counterpart: the declaration, and the instance of the class of functors that
a functor, a curried functor, or a type constructor takes, every function in a monad at the
identity monad alone where the reading takes it alone, or refuses with the reason where the
declaration has none. -/
def reifyDeclaration (packageNamespace name : Lean.Name) (identityAlone : Bool := false)
    (includeKind : DeclarationKind → Bool := fun _ ↦ true) :
    Lean.MetaM (List (Core.Declaration Tree Tree Tree)) := do
  let environment ← Lean.getEnv
  unless ExportTypeScript.isExported environment name do
    Lean.throwError (Refusal.render (.notExported name))
  let kind ← kindOf name
  unless includeKind kind do return []
  let reference ← declarationReferenceOf packageNamespace name
  let rules ← rulesOf
  let context : Reify.Context := { rules, packageNamespace, target := none }
  let comment := fun () ↦ documentationOf (Source.commentOf environment name)
  let derived := fun (role : ExportTypeScript.Derived) ↦
    documentationOf (Source.derivedCommentOf environment name role)
  -- A functor takes an instance of the class of functors, which the theory must give.
  let instanceOf := fun (typeParameters : List (Core.TypeParameter Tree)) ↦ do
    if (← functorClassOf).isNone then Lean.throwError (Refusal.render (.noInstanceClass name))
    return Core.Declaration.instance reference (← derived .instance) typeParameters none
  -- A function takes its signature after its type parameters, with a type parameter for every
  -- field whose value is a type of a bundled structure among its parameters, such as `State` of a
  -- coalgebra, and its body is read apart, where a target takes the function from the theory.
  let functionOf := fun (documentation : Core.Documentation)
      (typeParameters : List (Core.TypeParameter Tree)) (monad : Option Core.FunctionMonad)
      (rest : Lean.Expr) (value? : Option Lean.Expr) ↦
    unbundledOf rest value? fun bundledParameters unbundled ↦ do
      let unbundled ← normalizedOf rules unbundled
      return [Core.Declaration.function reference documentation
        (typeParameters.map (·.name)) (← bundledParameters.mapM binderNameOf) monad
        (← reify context (fuelOf unbundled) unbundled) none]
  -- A function in a monad is read at every monad that it is written at, each under the name of the
  -- function, as every target names a function at a monad by conventions of its own, and the one
  -- at the monad of the computations with the comment of its role.
  if kind matches .function then
    if let some readings ← functionMonadsOf rules (← Lean.getConstInfo name) identityAlone then
      return ← readings.flatMapM fun (information, monad) ↦
        parametersOf rules information fun parameters rest value? ↦ do
          let typeParameters ← parameters.toList.mapM (typeParameterOf context)
          match monad with
          | .computation .. =>
            functionOf (← derived .effect) typeParameters (some monad) rest value?
          | _ => functionOf (← comment ()) typeParameters (some monad) rest value?
  parametersOf rules (← Lean.getConstInfo name) fun parameters rest value? ↦ do
    let typeParameters ← parameters.toList.mapM (typeParameterOf context)
    let fieldsOf := fun (structureName : Lean.Name) (fields : List (Lean.Name × Lean.Expr)) ↦
      fields.mapM fun (field, fieldType) ↦ do
        return {
          name := ← fieldNameOf structureName field
          documentation := ← documentationOf (Source.fieldCommentOf environment structureName field)
          type := ← reify context (fuelOf fieldType) fieldType : Core.Field Tree }
    match kind with
    | .dataStructure =>
      let fields ← fieldsOf name (← fieldTypesOf name parameters)
      return [.data reference (← comment ()) (← derived .schema) (← derived .constructor) fields]
    | .structure =>
      let fields ← fieldsOf name (← fieldTypesOf name parameters)
      return [.structure reference (← comment ()) (← derived .constructor) typeParameters fields]
    | .refinement base condition =>
      return [.refinement reference (← comment ()) (← derived .schema)
        (← reify context (fuelOf base) base)
        (← declarationReferenceOf packageNamespace condition)]
    | .bundled =>
      let some value := value? | Lean.throwError (Refusal.render (.valuelessType name))
      let .const structureName _ := value.getAppFn
        | Lean.throwError (Refusal.render (.appliesNoStructure name))
      bundledFieldsOf rules value fun bundledParameters fields ↦ do
        -- A parameter with a default value, such as the monad of a kind of system, follows the
        -- type parameters of the fields, as a target requires.
        let ordered ← (← orderedOf parameters.toList bundledParameters).mapM
          (typeParameterOf context)
        -- The constructor takes an instance of every functor without a default value, which the
        -- class of functors gives.
        if ordered.any (fun parameter ↦ parameter.kind == .functor && parameter.default.isNone) &&
            (← functorClassOf).isNone then
          Lean.throwError (Refusal.render (.noConstructorClass name))
        -- The root builds every value of the structure: the declaration that labels the structure,
        -- where another declaration labels it, whose primitive constructor lends the structure its
        -- comment with the citation of the structure, and the structure itself otherwise, which
        -- takes the primitive constructor and the guard.
        let label? ← labelOf? name structureName
        let root ← match label? with
          | some label => do
            let primitive ← documentationOf
              (Source.derivedCommentOf environment label .primitiveConstructor)
            pure (Core.Root.label (← declarationReferenceOf packageNamespace label)
              { primitive with addresses := (← comment ()).addresses })
          | none => pure (.own (← derived .primitiveConstructor) (← derived .guard))
        let fields ← fieldsOf structureName fields
        -- A functor that a target names nowhere, such as the identity functor, leaves the fields
        -- of the structure unfolded, so the extension is an attempt, which a failure leaves out.
        let extended ← match label? with
          | some label => try
              let arguments ←
                (← typeArgumentsOf rules value.getAppFn value.getAppArgs.toList).mapM
                fun argument ↦ do
                  let argumentType ← Lean.Meta.inferType argument
                  if isFunctorType rules argumentType then
                    return DeclaredArgument.mk (← reifyFunctor context unfoldingDepth argument) true
                      .required []
                  return .mk (← reify context (fuelOf argument) argument)
                    (isTypeConstructorType argumentType) .required []
              let bundled ← bundledParameters.mapM fun parameter ↦ do
                return DeclaredArgument.mk (← reify context (fuelOf parameter) parameter) false
                  .required []
              pure (some (Tree.declared (← declarationReferenceOf packageNamespace label) false
                (arguments ++ bundled) value))
            catch _ => pure none
          | none => pure none
        -- A kind of system whose monad is a type parameter takes its constructor at the monad of
        -- Effect as well, with every type parameter but the monad, the monad, and the fields.
        let computationConstructor ←
          match ordered.find? (fun parameter ↦
              parameter.kind == .constructor && parameter.default.isSome),
            ← effectLabelOf? rules with
          | some monad, some effect =>
            pure [Core.Declaration.computationConstructor reference (← derived .effectConstructor)
              (ordered.filter (·.default.isNone)) monad.name
              (← declarationReferenceOf packageNamespace effect) fields]
          | _, _ => pure []
        return [.bundle reference (← comment ()) (← derived .constructor) root ordered extended
          fields] ++ computationConstructor
    | .functor =>
      let some value := value? | Lean.throwError (Refusal.render (.valuelessFunctor name))
      lambdaObjectOf rules value rest fun target object ↦ do
        let object ← reify { context with target := target.fvarId? } (fuelOf object) object
        return [.lambda reference (← comment ()) typeParameters object,
          ← instanceOf typeParameters]
    | .typeConstructor =>
      let some value := value? | Lean.throwError (Refusal.render (.valuelessTypeConstructor name))
      let .forallE _ domain _ _ := rest | Lean.throwError (Refusal.render (.noTypeConstructor name))
      -- The type constructor takes a type lambda whose type applies it to the object of the
      -- lambda, as a functor does.
      Lean.Meta.withLocalDeclD `target domain fun target ↦ do
        let object := Lean.mkApp value target
        let object ← reify { context with target := target.fvarId? } (fuelOf object) object
        return [.lambda reference (← comment ()) typeParameters object,
          ← instanceOf typeParameters]
    | .functorClass =>
      let some value := value? | Lean.throwError (Refusal.render (.valuelessType name))
      let .const structureName _ := value.getAppFn
        | Lean.throwError (Refusal.render (.appliesNoStructure name))
      functorFieldsOf rules value fun functor fields axioms ↦ do
        let laws ← axioms.mapM fun (field, statement) ↦
          lawOf context structureName functor field statement
        return [.functorClass reference (← comment ()) (← derived .constructor) (← derived .axioms)
          (← binderNameOf functor) (← fieldsOf structureName fields) laws]
    | .curriedFunctor =>
      let some value := value? | Lean.throwError (Refusal.render (.valuelessFunctor name))
      let some targetType := curriedTargetOf? rules rest
        | Lean.throwError (Refusal.render (.noCurriedFunctor name))
      -- The object of the curried functor takes a type parameter after those of the declaration.
      curriedObjectOf rules name value rest fun parameter functor ↦
        lambdaObjectOf rules functor targetType fun target object ↦ do
          let objectContext := { context with target := target.fvarId? }
          let record ← curriedRecordOf objectContext name object
          let objectParameter ← typeParameterOf context parameter
          return [.curried reference (← comment ()) typeParameters objectParameter.name
              (← reify objectContext (fuelOf object) object) record,
            ← instanceOf (typeParameters ++ [objectParameter])]
    | .type =>
      let some value := value? | Lean.throwError (Refusal.render (.valuelessType name))
      return [.alias reference (← comment ()) typeParameters (← reify context (fuelOf value) value)]
    | .function => functionOf (← comment ()) typeParameters none rest value?
    | .value =>
      -- The value is evaluated apart from the reading, by the kernel of Lean alone, from the right
      -- side of the equation that the rules give the value, where they give one.
      let expression ← match Translation.valueEquationOf? environment name with
        | some equation =>
          match (← Lean.getConstInfo equation).type.eq? with
          | some (_, _, right) => pure right
          | none => Lean.throwError (Refusal.render (.noValueEquality equation))
        | none => pure (Lean.mkConst name)
      let value ← match Evaluate.valueOf environment packageNamespace name unfoldingDepth rest
          expression with
        | .ok value => pure value
        | .error refusal => Lean.throwError refusal.render
      if let some structureName := Evaluate.foreignStructureOf? reference.module value then
        Lean.throwError (Refusal.render (.foreignStructureValue name structureName))
      return [.value reference (← comment ()) (← reify context (fuelOf rest) rest) value]

/-- Gives the trees of a module of the core that a module of the theory takes: the declarations of
the module that the theory gives a counterpart, in the order of their lines, every function in a
monad at the identity monad alone where the reading takes it alone, and the class of functors, where
the theory gives one a counterpart. A caller may select declarations before their values are read. -/
def reifyModule (packageNamespace module : Lean.Name) (identityAlone : Bool := false)
    (includeKind : DeclarationKind → Bool := fun _ ↦ true) :
    Lean.MetaM (Core.Module Tree Tree Tree) := do
  let source := Source.moduleOf (← Lean.getEnv) module
  return {
    module
    declarations := ← source.declarations.flatMapM fun name ↦
      reifyDeclaration packageNamespace name identityAlone includeKind
    functorClass := ← (← functorClassOf).mapM (declarationReferenceOf packageNamespace) }

end Translator.Lean
