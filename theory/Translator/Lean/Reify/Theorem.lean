/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Specification
public import Lean.Meta.Basic
public import Translation.Rule

import Translator.Lean.Reify.Declaration
import Translator.Lean.Term

/-!
# Theorem

The module defines the reading of a theorem of the theory into its tree: the data that a test draws
for every variable of the theorem but its type variables and their instances, its hypotheses, the
leading {lit}`have`s of its conclusion, the two sides of its conclusion, an equation, and the way a
test compares them, under the variables of the theorem. It defines as well the reading of the laws
of the class of functors at the instance of a functor into tests of the core: the instance at its
type arguments, the data of the morphisms of every law, and the data of a value of the functor.

## Implementation Notes

A test draws a type variable and the state space of a system that is a variable at three values, a
function from a type variable as the table of its three values, a record or a tuple for a product,
an option and a result for an option and a coproduct of data, nothing for the type of one value,
the schema of a structure of data, a stream as a prefix of it, and a system as the table of its
structure, so the reading draws the data from the type of a variable, as
{name}`Translator.Lean.normalizedOf` reads it.

A morphism of the category of types is drawn as a function whose parameter takes the name of its
domain where its domain is a type parameter whose name is a word, as a type of the theory names it,
and the name {lit}`value` otherwise.

The tree lives under the variables of the theorem and its {lit}`have`s, so the reading runs a
computation on it there and refuses with the reason that the computation gives, whose expressions
name the variables.

A conclusion that equates two streams compares a prefix of each, as long as the one stream that the
test draws, and a stream of streams has no prefix that a test compares.

A law of the class of functors draws its value as the value that the equation of the instance binds,
as the equation states the object of the functor in the terms that the rules read, and a functor
that takes functors, whose equation binds them as variables without data, at its sample. The
requirements of a computation are the second argument of the declaration that states the monad of
Effect and the first of the reader that it unfolds to, which both the data of a computation and the
type arguments of an instance read.
-/

public section

namespace Translator.Lean

open Falkara

/-- Gives the failure, the requirements, and the value of a type of a computation of the monad of
Effect, as the theory states it, by the declaration that states the monad of Effect, or as it
unfolds, {lit}`ReaderT R (Except E) X`, where the type is one. -/
def computationOf? (rules : List Translation.Rule) (type : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  match type with
  | .app (.app (.app (.const head _) first) second) value =>
    if (← effectLabelOf? rules) == some head then return some (first, second, value)
    match second with
    | .app (.const except _) failure =>
      return if Translation.formerOf? rules head == some .reader &&
        Translation.formerOf? rules except == some .except then some (failure, first, value)
        else none
    | _ => return none
  | _ => return none

/-- Gives the data that a test draws for a value of a type, as {name}`normalizedOf` reads the type,
or refuses with the reason where the type has none or the fuel runs out. -/
def drawOf (rules : List Translation.Rule) (packageNamespace : Lean.Name) :
    Nat → Lean.Expr → Lean.MetaM Core.Draw
  | 0, type => Lean.throwError (Refusal.render (.fuel type))
  | fuel + 1, type => do
    let environment ← Lean.getEnv
    -- A part of an option, a tuple, or a result is data alone, as a schema draws them.
    let dataOf := fun (part : Lean.Expr) ↦ do
      let draw ← drawOf rules packageNamespace fuel part
      if draw.reads then Lean.throwError (Refusal.render (.drawnFunctionInData type))
      return draw
    -- An object that is a structure whose fields the declaration of its functor names takes a
    -- record, as a type of the theory takes one.
    if let some record ← recordOf? rules type then
      return .record (← record.fields.mapM fun (_, name, fieldType) ↦ do
        return (name, ← drawOf rules packageNamespace fuel (← normalizedOf rules fieldType)))
    if let some (domain, codomain) := morphismOf? rules type then
      let name ← match domain with
        | .fvar parameter => do
          let parameterName := (← parameter.getUserName).toString
          pure (if parameterName.all Char.isAlphanum then parameterName.decapitalize else "value")
        | _ => pure "value"
      unless domain.isFVar &&
          (← Lean.Meta.whnfR (← Lean.Meta.inferType domain)).isSort do
        Lean.throwError (Refusal.render (.drawnFunction type))
      return .table [name] (← drawOf rules packageNamespace fuel codomain)
    -- A computation of the monad of Effect, as the theory states it or as it unfolds, takes the
    -- result of the value that it fails with or gives.
    if let some (failure, _, value) ← computationOf? rules type then
      return .computation (← dataOf failure) (← drawOf rules packageNamespace fuel value)
    match type with
    | .mdata _ inner => drawOf rules packageNamespace fuel inner
    | .forallE .. =>
      let rec collect (used : List String) : Nat → Lean.Expr → Lean.MetaM (List String × Lean.Expr)
        | 0, remaining => Lean.throwError (Refusal.render (.fuel remaining))
        | fuel + 1, .mdata _ inner => collect used fuel inner
        | fuel + 1, remaining@(.forallE name domain body _) => do
          if let .fvar parameter := domain then
            if (← Lean.Meta.whnfR (← parameter.getType)).isSort && !body.hasLooseBVars then
              let raw := name.eraseMacroScopes.toString
              let chosen := if used.contains raw then s!"{raw}{used.length}" else raw
              return ← collect (used ++ [chosen]) fuel body
          if used.isEmpty then Lean.throwError (Refusal.render (.drawnFunction remaining))
          return (used, remaining)
        | _, remaining => return (used, remaining)
      let (parameters, result) ← collect [] (fuel + 1) type
      return .table parameters (← drawOf rules packageNamespace fuel result)
    | .app (.const former _) element =>
      if Translation.formerOf? rules former == some .option then
        return .option (← dataOf element)
      undrawn rules type
    | .app (.app (.const former _) first) second =>
      match Translation.formerOf? rules former with
      | some .product => return .tuple (← dataOf first) (← dataOf second)
      | some .sum => return .result (← dataOf first) (← dataOf second)
      | _ => undrawn rules type
    | .const name _ =>
      match Translation.formerOf? rules name with
      | some .unit => return .unit
      | some .rational => return .rational
      | _ =>
        unless ExportTypeScript.isExported environment name &&
            (← kindOf name) matches .dataStructure do
          Lean.throwError (Refusal.render (.undrawnDeclaration name))
        testModuleOf name
        return .schema (← declarationReferenceOf packageNamespace name)
    | _ => undrawn rules type
where
  /-- Gives the three values of a type variable or of the state space of a system that is a
  variable, such as {lit}`machine.V`, or refuses where the type is neither. -/
  undrawn (rules : List Translation.Rule) (type : Lean.Expr) : Lean.MetaM Core.Draw := do
    if (← parameterObjectOf rules type).isSome then
      Lean.throwError (Refusal.render (.drawnMonadicSystem type))
    let environment ← Lean.getEnv
    let stateSpace := match type.getAppFn, type with
      | .const name _, .app _ (.fvar _) => (environment.getProjectionFnInfo? name).isSome
      | _, _ => false
    unless (type.isFVar || stateSpace) &&
        (← Lean.Meta.whnfR (← Lean.Meta.inferType type)).isSort do
      Lean.throwError (Refusal.render (.undrawnType type))
    return .values

/-- Gives the variable that a test draws for a binder of a theorem, with the hypothesis that it
states where it is one, or neither where it binds a type variable or an instance, or refuses with
the reason where it has no data or states no hypothesis that a test can skip the values of. -/
def variableOf (rules : List Translation.Rule) (packageNamespace name : Lean.Name)
    (statements : List Lean.Expr) (effect : Bool) (binder : Lean.Expr) :
    Lean.MetaM (Option Core.Variable × Option (Bool × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let environment ← Lean.getEnv
  let type ← Lean.Meta.inferType binder
  -- A type variable takes the three values that the test draws at, and an instance of a class on
  -- it constrains it, so neither is a variable of the test.
  if isParameterType rules type || (← Lean.Meta.isClass? type).isSome then
    return (none, none)
  if ← Lean.Meta.isProp type then
    return ← match type.getAppFn, type.getAppArgs.toList with
      | .const ``Ne _, [sides, left, right] => pure (none, some (false, sides, left, right))
      | .const ``Eq _, [sides, left, right] => pure (none, some (true, sides, left, right))
      | _, _ => Lean.throwError (Refusal.render (.noHypothesis type))
  let binderName ← binderNameOf binder
  if ["actual", "expected"].contains binderName then
    Lean.throwError (Refusal.render (.sideVariable name binderName))
  -- A natural number of a theorem in a monad is the count of the prefixes that it compares.
  if effect && type == .const ``Nat [] then return (some (.value binderName .count), none)
  let reduced ← Lean.Meta.whnfR type
  if let .app (.const stream _) element := type then
    if Translation.formerOf? rules stream == some .stream then
      -- A stream is drawn as a prefix of it, which has a first element where the theorem takes
      -- the first element of the stream.
      let elementDraw ← drawOf rules packageNamespace (fuelOf element) element
      if elementDraw.reads then Lean.throwError (Refusal.render (.drawnFunctionInData type))
      let headed := statements.any fun statement ↦ (statement.find? fun
        | .app (.app (.const head _) _) taken =>
          Translation.isStructural rules .head head && taken == binder
        | _ => false).isSome
      return (some (.stream binderName elementDraw headed), none)
  if let some structureName ← bundledOf reduced then
    let .const declaration _ := type.getAppFn
      | Lean.throwError (Refusal.render (.undrawnType type))
    unless ExportTypeScript.isExported environment declaration &&
        (← kindOf declaration) matches .bundled do
      Lean.throwError (Refusal.render (.undrawnDeclaration declaration))
    -- A system is drawn as the table of its structure, which its constructor reads.
    let (field, table) ← bundledFieldsOf rules reduced fun _ fields ↦ do
      match fields with
      | [(field, shape)] =>
        return (← fieldNameOf structureName field,
          ← drawOf rules packageNamespace (fuelOf shape) shape)
      | _ => Lean.throwError (Refusal.render (.drawnSystemFields declaration))
    testModuleOf declaration
    return (some (.system binderName (← declarationReferenceOf packageNamespace declaration) field
      table effect), none)
  return (some (.value binderName (← drawOf rules packageNamespace (fuelOf type) type)), none)

/-- Reads a theorem of the theory directly into a {name}`Core.Specification`, refusing in the
active local context where the theorem or any of its terms has no test. -/
def reifyTheorem (packageNamespace name : Lean.Name)
    (unavailable : Core.Primitive → Option String := fun _ ↦ none) :
    Lean.MetaM Core.Specification := do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let documentation := Source.commentOf environment name
  Lean.Meta.forallTelescope (← Lean.getConstInfo name).type fun binders conclusion ↦ do
    let some monad ← binders.toList.findM? fun binder ↦ do
        return isTypeConstructorType (← Lean.Meta.inferType binder)
      | readUnder rules documentation binders.toList conclusion false
    -- A theorem in every lawful monad is read at the monad of Effect, the monad and every instance
    -- on it instantiated there at failures and requirements that are type variables.
    let .forallE _ (.sort (.succ level)) _ _ := (← Lean.Meta.inferType monad).cleanupAnnotations
      | Lean.throwError (Refusal.render (.noEffectMonad name))
    let some effect ← effectLabelOf? rules
      | Lean.throwError (Refusal.render (.noEffectMonad name))
    let constraints ← binders.toList.filterM fun binder ↦ do
      let type ← Lean.Meta.inferType binder
      return (← Lean.Meta.isClass? type).isSome && type.containsFVar monad.fvarId!
    Lean.Meta.withLocalDecl `E .implicit (.sort (.succ level)) fun failure ↦
      Lean.Meta.withLocalDecl `R .implicit (.sort (.succ level)) fun requirements ↦ do
        let monadValue := Lean.mkApp2 (Lean.mkConst effect [level]) failure requirements
        let instances ← constraints.foldlM (init := #[]) fun instances constraint ↦ do
          let constraintType := (← Lean.Meta.inferType constraint).replaceFVars
            (#[monad] ++ (constraints.take instances.size).toArray) (#[monadValue] ++ instances)
          let some found ← Lean.Meta.synthInstance? constraintType
            | Lean.throwError (Refusal.render (.noMonadInstance name constraintType))
          return instances.push found
        let kept := binders.filter fun binder ↦ binder != monad && !constraints.contains binder
        let instantiated := (← Lean.Meta.mkForallFVars kept conclusion).replaceFVars
          (#[monad] ++ constraints.toArray) (#[monadValue] ++ instances)
        Lean.Meta.forallTelescope instantiated fun binders conclusion ↦
          readUnder rules documentation binders.toList conclusion true
where
  /-- Reads the theorem under its variables, at the monad of Effect where it holds in every lawful
  monad. -/
  readUnder (rules : List Translation.Rule) (documentation : Except Refusal Core.Documentation)
      (binders : List Lean.Expr) (conclusion : Lean.Expr) (effect : Bool) :
      Lean.MetaM Core.Specification := do
    let statements := conclusion :: (← binders.mapM Lean.Meta.inferType)
    let read ← binders.mapM (variableOf rules packageNamespace name statements effect)
    let variables := read.filterMap (·.1)
    let streams := variables.filterMap fun
      | .stream streamName .. => some streamName
      | _ => none
    let termContext : TermContext := { rules, packageNamespace, streams, unavailable }
    let hypotheses ← (read.filterMap (·.2)).mapM fun (equal, sides, left, right) ↦ do
      return {
        equal
        left := ← termOf termContext (fuelOf left) (some sides) left
        right := ← termOf termContext (fuelOf right) (some sides) right }
    let testName := (name.replacePrefix packageNamespace .anonymous).toString
    underHaves termContext testName documentation variables hypotheses [] effect
      (fuelOf conclusion) conclusion
  /-- Takes the leading {lit}`have`s of the conclusion one at a time and translates the equation
  under them into a {name}`Core.Specification`. -/
  underHaves (termContext : TermContext) (testName : String)
      (documentation : Except Refusal Core.Documentation) (variables : List Core.Variable)
      (hypotheses : List Core.Hypothesis) (haves : List (String × Core.Term))
      (effect : Bool) (fuel : Nat) (conclusion : Lean.Expr) : Lean.MetaM Core.Specification := do
    match fuel, conclusion with
    | 0, .letE .. => Lean.throwError (Refusal.render (.fuel conclusion))
    | fuel + 1, .letE haveName type value body _ =>
      let term ← termOf termContext (fuelOf value) (some type) value
      Lean.Meta.withLetDecl haveName type value fun binder ↦
        underHaves termContext testName documentation variables hypotheses
          (haves ++ [(haveName.toString, term)]) effect fuel (body.instantiate1 binder)
    | _, _ =>
      let .app (.app (.app (.const ``Eq _) type) left) right := conclusion
        | Lean.throwError (Refusal.render (.noEquation conclusion))
      let finish := fun (leftExpr rightExpr sideType : Lean.Expr)
          (comparison : Core.Comparison) (computation : Bool) ↦ do
        let leftTerm ← termOf termContext (fuelOf leftExpr) (some sideType) leftExpr
        let rightTerm ← termOf termContext (fuelOf rightExpr) (some sideType) rightExpr
        -- The documentation comes after every term, so a theorem without a test refuses for the
        -- reason of its terms before the lack of a comment.
        let documentation ← match documentation with
          | .ok doc => pure doc
          | .error refusal => Lean.throwError refusal.render
        return {
          name := testName, documentation, variables, hypotheses, haves
          left := leftTerm, right := rightTerm, comparison, computation }
      -- A theorem in a monad equates the prefixes of two streams in the monad at a count, which a
      -- test compares by the results of the prefixes of the streams.
      if effect then
        if let (.app leftStream count@(.fvar _), .app rightStream count') := (left, right) then
          if count == count' then
            return ← finish leftStream rightStream (← Lean.Meta.inferType leftStream)
              (.computation (← binderNameOf count) termContext.streams.head?) effect
      -- Two streams are compared by a prefix of each, as long as the stream that the test draws,
      -- or of a fixed length where it draws none.
      let comparison ← match type with
        | .app (.const former _) element =>
          match Translation.formerOf? termContext.rules former with
          | some .stream | some .sequence =>
            if (element.find? fun part ↦ match part with
                | .const nested _ =>
                  Translation.formerOf? termContext.rules nested == some .stream ||
                    Translation.formerOf? termContext.rules nested == some .sequence
                | _ => false).isSome then
              Lean.throwError (Refusal.render (.streamOfStreams conclusion))
            match termContext.streams with
            | [] => pure (Core.Comparison.prefix none
                (Translation.formerOf? termContext.rules former == some .stream))
            | [stream] => pure (.prefix (some stream)
                (Translation.formerOf? termContext.rules former == some .stream))
            | _ => Lean.throwError (Refusal.render (.severalStreams conclusion name))
          | _ => pure .values
        | _ => pure .values
      finish left right type comparison false

/-- Gives the instance of the class of functors that a test of a law calls for a functor of a
sample: the instance of a curried functor for its object, at the type arguments of the curried
functor and at the object, and the instance of a functor for its application to type arguments, at
every type argument that is no functor and at the instance of every functor among them, every type
argument at the three values, or refuses with the reason where the functor applies no declaration or
the fuel runs out. -/
def lawInstanceOf (rules : List Translation.Rule) (packageNamespace : Lean.Name) :
    Nat → Lean.Expr → Lean.MetaM Core.LawInstance
  | 0, functor => Lean.throwError (Refusal.render (.fuel functor))
  | fuel + 1, functor => do
    let .const name _ := functor.getAppFn
      | Lean.throwError (Refusal.render (.noTypeLambda functor))
    if let #[_, _, _, _, curried, _] := functor.getAppArgs then
      if Translation.isStructural rules .functorObject name then
        let .const curriedName _ := curried.getAppFn
          | Lean.throwError (Refusal.render (.noTypeLambda curried))
        let arguments ← typeArgumentsOf rules curried.getAppFn curried.getAppArgs.toList
        return .mk (← declarationReferenceOf packageNamespace curriedName)
          (List.replicate (arguments.length + 1) .values) []
    let arguments ← typeArgumentsOf rules functor.getAppFn functor.getAppArgs.toList
    let functors ← arguments.filterM fun argument ↦
      return isFunctorType rules (← Lean.Meta.inferType argument)
    return .mk (← declarationReferenceOf packageNamespace name)
      ((arguments.filter (!functors.contains ·)).map fun _ ↦ .values)
      (← functors.mapM (lawInstanceOf rules packageNamespace fuel))

/-- Gives the tests of the laws of the class of functors at the instance of a functor, given the
type parameters of the instance by their names and their kinds: the instance at every type
parameter at the three values, but at the requirements of a computation, the type parameter that
the value of the equation of the instance takes as its requirements, the morphisms of every law as
the axiom of the class draws them, and a value of the functor as the value of the equation draws
it, and a functor that takes functors at its sample, a declaration that applies it to functors with
instances, or refuses with the reason where the theory gives no class of functors, the rules give
the functor no equation or no sample, or two values of the functor have no comparison. -/
def instanceLawsOf (packageNamespace functor : Lean.Name)
    (typeParameters : List (String × Core.ParameterKind)) :
    Lean.MetaM (List Core.InstanceLaw) := do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let some functorClass ← functorClassOf
    | Lean.throwError (Refusal.render (.noInstanceClass functor))
  let reference ← declarationReferenceOf packageNamespace functor
  let (lawInstance, value) ← if typeParameters.any (·.2 == .functor) then
      -- A functor that takes functors takes its instance and its value at its sample, the object
      -- of the functor that the sample gives at a type parameter.
      let some sample := Translation.instanceSampleOf? environment functor
        | Lean.throwError (Refusal.render (.noInstanceSample functor))
      let information ← Lean.getConstInfo sample
      let some sampleValue := information.value?
        | Lean.throwError (Refusal.render (.noInstanceSample functor))
      Lean.Meta.forallTelescope information.type fun parameters functorType ↦ do
        let lawInstance ← lawInstanceOf rules packageNamespace unfoldingDepth
          (sampleValue.beta parameters)
        let (.const _ levels, some source) := (functorType.getAppFn, functorType.getAppArgs[0]?)
          | Lean.throwError (Refusal.render (.noFunctorType functorType))
        let objectConstant ← structuralConstantOf rules .functorObject
        Lean.Meta.withLocalDeclD `X source fun object ↦ do
          let type ← normalizedOf rules (Lean.mkAppN (.const objectConstant levels)
            (functorType.getAppArgs ++ #[Lean.mkAppN
              (.const sample (information.levelParams.map .param)) parameters, object]))
          let draw ← drawOf rules packageNamespace (fuelOf type) type
          unless draw.compares do Lean.throwError (Refusal.render (.noEquivalence type))
          return (lawInstance, draw)
    else
      let some equation := Translation.instanceEquationOf? environment functor
        | Lean.throwError (Refusal.render (.noInstanceEquation functor))
      Lean.Meta.forallTelescope (← Lean.getConstInfo equation).type fun binders _ ↦ do
        let some binder := binders.back?
          | Lean.throwError (Refusal.render (.noInstanceEquality equation))
        let type ← normalizedOf rules (← Lean.Meta.inferType binder)
        -- The requirements of a computation are the type parameter of their name, as the equation
        -- binds every type parameter of the instance by its name in a target.
        let requirements ← match ← computationOf? rules type with
          | some (_, .fvar requirements, _) => pure (some (← requirements.getUserName).toString)
          | _ => pure none
        let draw ← drawOf rules packageNamespace (fuelOf type) type
        unless draw.compares do Lean.throwError (Refusal.render (.noEquivalence type))
        return (.mk reference (typeParameters.map fun (name, _) ↦
            if some name == requirements then .requirements else .values) [],
          draw)
  parametersOf rules (← Lean.getConstInfo functorClass) fun _ _ classValue? ↦ do
    let some classValue := classValue?
      | Lean.throwError (Refusal.render (.valuelessType functorClass))
    let .const structureName _ := classValue.getAppFn
      | Lean.throwError (Refusal.render (.appliesNoStructure functorClass))
    functorFieldsOf rules classValue fun _ _ axioms ↦ axioms.mapM fun (field, statement) ↦
      -- Every morphism of a law is drawn as a test draws a morphism of a theorem.
      Lean.Meta.forallTelescope statement fun binders _ ↦ do
        let morphisms ← binders.toList.filterMapM fun binder ↦ do
          let type ← Lean.Meta.inferType binder
          if (← Lean.Meta.whnfR type).isSort then return none
          return some (← binderNameOf binder, ← drawOf rules packageNamespace (fuelOf type) type)
        return {
          documentation := ← documentationOf (Source.fieldCommentOf environment structureName field)
          «instance» := lawInstance
          law := ← fieldNameOf structureName field
          morphisms
          value }

end Translator.Lean
