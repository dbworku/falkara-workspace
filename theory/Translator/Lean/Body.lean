/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Lean.Meta.Basic
public import Translator.Lean.Elaborate.Term
public import Translator.Lean.Elaborate.Type

import Translator.Fresh
import Translator.Lean.Reify.Term

/-!
# Body

The module defines the reading of the body of a function of the theory: the term of its definition,
as the kernel of Lean holds it, after its type parameters and under a local for every parameter of
its signature, read at the type of its result and translated into a term of the core, with the
name of every parameter, and with the type of the core of every carrier that the body builds as a
product of the carriers of its parameters, such as {lit}`first.V × second.V`, or as the type of
one value, such as the carrier of the machine of a function. The module defines as well the closed
types that a term names where a target cannot infer them, with the types of the core that they
take, which a vector and a design give the translation of their terms.

## Implementation Notes

The body is the value of the definition as it stands, neither unfolded nor reduced, so the term of
the core keeps the form that the theory writes, and what the reading unfolds is the rules of the
translator alone. The body of the instance of a functor is the right side of the equation that the
rules give the functor, which states the action of the functor on a morphism at a value, as the
action of a functor of Mathlib is written in the terms of Mathlib, which no rule reads.

The definition opens a function for every parameter of its signature, each binding a name that the
theory writes, so a definition that leaves a parameter to its body, as an eta-reduced definition
does, or that takes a parameter apart at once refuses, as the body would name no parameter.

The carrier of a parameter, such as {lit}`first.V`, takes the type parameter that the signature
gives it, {lit}`FirstState` where several parameters bundle types and {lit}`State` otherwise, as
the type parameters of a function name its carriers, so the type of a product of carriers names
the type parameters of the function. A type parameter of the definition is the type parameter of
the signature of the same name. Every function of the body whose parameter is of such a type, or of
a product of them and of the types of the core without parameters, such as the natural numbers,
takes the type, as a target infers no type of the parameters of a function that it composes before
it passes it on, such as the step of an accumulating map, and infers the type of the state of a
left fold from the initial value alone, whose literals are narrower than the state.
-/

public section

namespace Translator.Lean

/-- Gives the type of the core of a carrier that a body builds of the carriers of its parameters,
given every projection of the carrier of a parameter with the name of its type parameter: the type
parameter for a carrier of a parameter, the type of one value for the type of one value, such as
the carrier of the machine of a function, and the product of the types of its components for a
product, where a component may as well be a rational number, a string, a boolean, a character, or a
natural number, or none for any other type. -/
def carrierTypeOf (rules : List Falkara.Translation.Rule)
    (carriers : List (Lean.Expr × String)) : Nat → Lean.Expr → Option Core.TypeTerm
  | 0, _ => none
  | fuel + 1, expression =>
    match carriers.lookup expression, expression.getAppFn, expression.getAppArgs with
    | some name, _, _ => some (.parameter name)
    | none, .const unit _, #[] =>
      if Falkara.Translation.formerOf? rules unit == some .unit then some .unit else none
    | none, .const product _, #[first, second] =>
      if Falkara.Translation.formerOf? rules product == some .product then do
        -- A component of a product of carriers may be a type of the core without parameters.
        let component := fun (component : Lean.Expr) ↦
          match component with
          | .const former [] =>
            match Falkara.Translation.formerOf? rules former with
            | some .rational => some .rational
            | some .string => some .string
            | some .boolean => some .boolean
            | some .character => some .character
            | some .natural => some .natural
            | _ => carrierTypeOf rules carriers fuel component
          | _ => carrierTypeOf rules carriers fuel component
        return .product none [.mk "fst" (← component first), .mk "snd" (← component second)]
      else none
    | none, _, _ => none

/-- Gives every subterm of an expression that may be a carrier that a body builds, each once: a
constant, as the type of one value is, and an application of a constant to two arguments, as a
product of two types is. -/
def carrierCandidatesOf : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, expression =>
    let inner := match expression with
      | .app function argument =>
        carrierCandidatesOf fuel function ++ carrierCandidatesOf fuel argument
      | .lam _ domain body _ | .forallE _ domain body _ =>
        carrierCandidatesOf fuel domain ++ carrierCandidatesOf fuel body
      | .letE _ type value body _ =>
        carrierCandidatesOf fuel type ++ carrierCandidatesOf fuel value ++
          carrierCandidatesOf fuel body
      | .mdata _ expression | .proj _ _ expression => carrierCandidatesOf fuel expression
      | _ => []
    let own := match expression.getAppFn, expression.getAppArgs with
      | .const _ _, #[] | .const _ _, #[_, _] => [expression]
      | _, _ => []
    (own ++ inner).eraseDups

/-- Gives the projection of the carrier of every parameter of a function that bundles a type, in
both forms that Lean holds a projection in, with the name of the type parameter that the signature
of the function gives it, the name of the field after the parameter where several parameters bundle
types, such as {lit}`FirstState`, and the name of the field alone otherwise. -/
def carriersOf (parameters : List Lean.Expr) : Lean.MetaM (List (Lean.Expr × String)) := do
  let bundled ← parameters.filterMapM fun parameter ↦ do
    let some structureName ← bundledOf (← Lean.Meta.whnfR (← Lean.Meta.inferType parameter))
      | return none
    let fields ← (Lean.getStructureFields (← Lean.getEnv) structureName).toList.zipIdx.filterM
      fun (field, _) ↦ do
        return (← Lean.Meta.whnfR (← Lean.Meta.inferType
          (← Lean.Meta.mkProjection parameter field))).isSort
    return some (parameter, structureName, fields)
  let several := bundled.length > 1
  bundled.flatMapM fun (parameter, structureName, fields) ↦ do
    let binder ← binderNameOf parameter
    fields.flatMapM fun (field, index) ↦ do
      let fieldName ← fieldNameOf structureName field
      let name := if several then s!"{binder.capitalize}{fieldName}" else fieldName
      return [(← Lean.Meta.mkProjection parameter field, name),
        (.proj structureName index parameter, name)]

/-- Gives the body of a function of the theory, the term of its definition by the names of the
parameters of its signature, or refuses with the reason where the definition has no value, opens
no function binding a name for every parameter of the signature, or has no term of the core. -/
def bodyOf (context : Elaborate.TermContext) (packageNamespace name : Lean.Name) :
    Lean.MetaM (Except Refusal Core.Body) := do
  parametersOf context.rules (← Lean.getConstInfo name) fun typeParameters rest value? ↦ do
    let some value := value? | return .error (.noBody name)
    -- A type parameter is the type parameter of the signature of the same name.
    let named ← typeParameters.toList.mapM fun parameter ↦ do
      return (parameter, ← binderNameOf parameter)
    let arity := rest.getForallArity
    Lean.Meta.lambdaBoundedTelescope value arity fun parameters body ↦ do
      let names ← parameters.toList.mapM fun parameter ↦ do
        let .fvar parameterId := parameter | return none
        let userName ← parameterId.getUserName
        return if userName.hasMacroScopes then none else some userName.toString
      let some names := names.mapM id | return .error (.bodyParameters name)
      unless names.length == arity do return .error (.bodyParameters name)
      let expected ← Lean.Meta.instantiateForall rest parameters
      let carriers := named ++ (← carriersOf parameters.toList)
      let types := carriers.map (fun (carrier, name) ↦ (carrier, Core.TypeTerm.parameter name)) ++
        (carrierCandidatesOf (fuelOf body) body).filterMap fun candidate ↦
          (carrierTypeOf context.rules carriers (fuelOf candidate) candidate).map (candidate, ·)
      let tree ← reifyTerm context.rules packageNamespace (fuelOf body) (some expected) body
      return do
        let term ← tree.toTerm { context with types }
          (tree.source.approxDepth.toNat + unfoldingDepth)
        -- The names that the implementation of the function keeps for itself, its rest parameter,
        -- the parameter of the function that a pipe applies, and its own name, which it calls.
        return Core.Body.freshen ["args", "piped", match name with
          | .str _ last => last
          | _ => ""]
          { parameters := names, term }

/-- Gives the action on a morphism at a value of a functor that the theory gives an instance, the
right side of the equation that the rules of the translator give the functor, by the names of the
morphism and the value, the last two variables of the equation, or refuses with the reason where
the functor has no equation, the equation is no equality of a morphism at a value, or its right
side has no term of the core. -/
def instanceBodyOf (context : Elaborate.TermContext) (packageNamespace functor : Lean.Name) :
    Lean.MetaM (Except Refusal Core.Body) := do
  let some equation := Falkara.Translation.instanceEquationOf? (← Lean.getEnv) functor
    | return .error (.noInstanceEquation functor)
  Lean.Meta.forallTelescope (← Lean.getConstInfo equation).type fun binders statement ↦ do
    let some (_, left, right) := statement.eq? | return .error (.noInstanceEquality equation)
    let some value := binders.back? | return .error (.noInstanceEquality equation)
    let some morphism := binders.pop.back? | return .error (.noInstanceEquality equation)
    -- The right side is read at the type of the left side as the reading gives it, the object of
    -- the functor, which names the fields of a pair where its declaration names them.
    let tree ← reifyTerm context.rules packageNamespace (fuelOf right)
      (some (← shapeOf context.rules (fuelOf left) left)) right
    let parameters := [← binderNameOf morphism, ← binderNameOf value]
    return do
      let term ← tree.toTerm context (tree.source.approxDepth.toNat + unfoldingDepth)
      return Core.Body.freshen [] { parameters, term }

/-- Gives every closed type that a term may name where a target cannot infer it: the type of every
parameter of a function, and every argument of an application, which holds the carrier of every
structure that the term builds. -/
def candidateTypesOf : Lean.Expr → List Lean.Expr
  | .lam _ domain body _ => domain :: candidateTypesOf body
  | .app function argument => candidateTypesOf function ++ argument :: candidateTypesOf argument
  | .letE _ _ value body _ => candidateTypesOf value ++ candidateTypesOf body
  | .mdata _ inner => candidateTypesOf inner
  | _ => []

/-- Gives the type of the core that a closed type of Lean takes, or none where it takes none. -/
def coreTypeOf (context : Elaborate.Context) (packageNamespace : Lean.Name) (type : Lean.Expr) :
    Lean.MetaM (Option Core.TypeTerm) := do
  if type.hasFVar || type.hasMVar || type.hasLooseBVars then return none
  unless ← Lean.Meta.isType type do return none
  tryCatch
    (do
      let tree ← reify { rules := context.rules, packageNamespace, target := none } (fuelOf type)
        type
      return (tree.toType context).toOption)
    fun _ ↦ return none

/-- Gives the tree of a term of Lean read at its type and the term of the core that the tree takes,
or the refusal of the tree, given the context of the translation, the namespace of the package, and
the reason why the target does not implement a primitive, where it does not. Every closed type that
the term names where a target cannot infer it takes its type of the core. -/
def termOf (context : Elaborate.Context) (packageNamespace : Lean.Name)
    (unavailable : Core.Primitive → Option String) (type term : Lean.Expr) :
    Lean.MetaM (TermTree × Except Refusal Core.Term) := do
  let tree ← reifyTerm context.rules packageNamespace (fuelOf term) (some type) term
  let types ← (candidateTypesOf term).eraseDups.filterMapM fun type ↦ do
    return (← coreTypeOf context packageNamespace type).map (type, ·)
  let fuel := tree.source.approxDepth.toNat + unfoldingDepth
  return (tree, tree.toTerm { rules := context.rules, streams := [], unavailable, types } fuel)

end Translator.Lean
