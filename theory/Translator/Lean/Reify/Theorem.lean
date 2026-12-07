/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Lean.Reify.Theorem.Draw -- shake: keep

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
      if haveName.hasMacroScopes then
        Lean.throwError (Refusal.render (.unnamedBinder conclusion))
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
