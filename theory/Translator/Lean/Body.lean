/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Lean.Meta.Basic
public import Translator.Lean.Elaborate.Type
public import Translator.Lean.Term

import Translator.Fresh
import Translator.Lean.Reify.Declaration

/-!
# Body

The module defines the reading of the body of a function of the theory: the term of its definition,
as the kernel of Lean holds it, after its type parameters and under a local for every parameter of
its signature, translated directly into a term of the core with on-demand carrier type resolution,
and the reading of closed types where a target cannot infer them.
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
parameters of its signature, or refuses with the rendered reason where the definition has no value,
opens no function binding a name for every parameter of the signature, or has no term of the core.
-/
def bodyOf (rules : List Falkara.Translation.Rule) (unavailable : Core.Primitive → Option String)
    (packageNamespace name : Lean.Name) : Lean.MetaM (Except Lean.MessageData Core.Body) := do
  parametersOf rules (← Lean.getConstInfo name) fun typeParameters rest value? ↦ do
    let some value := value? | return .error (Refusal.render (.noBody name))
    let named ← typeParameters.toList.mapM fun parameter ↦ do
      return (parameter, ← binderNameOf parameter)
    let arity := rest.getForallArity
    Lean.Meta.lambdaBoundedTelescope value arity fun parameters body ↦ do
      let names ← parameters.toList.mapM fun parameter ↦ do
        let .fvar parameterId := parameter | return none
        let userName ← parameterId.getUserName
        return if userName.hasMacroScopes then none else some userName.toString
      let some names := names.mapM id | return .error (Refusal.render (.bodyParameters name))
      unless names.length == arity do return .error (Refusal.render (.bodyParameters name))
      let expected ← Lean.Meta.instantiateForall rest parameters
      let carriers := named ++ (← carriersOf parameters.toList)
      let termContext : TermContext := {
        rules, packageNamespace, unavailable
        typeOf := fun candidate ↦ return carrierTypeOf rules carriers (fuelOf candidate) candidate }
      try
        let term ← termOf termContext (fuelOf body) (some expected) body
        return .ok (Core.Body.freshen [] { parameters := names, term })
      catch error => return .error error.toMessageData

/-- Gives the action on a morphism at a value of a functor that the theory gives an instance, the
right side of the equation that the rules of the translator give the functor, by the names of the
morphism and the value, the last two variables of the equation, or refuses with the rendered reason.
-/
def instanceBodyOf (rules : List Falkara.Translation.Rule)
    (unavailable : Core.Primitive → Option String) (packageNamespace functor : Lean.Name) :
    Lean.MetaM (Except Lean.MessageData Core.Body) := do
  let some equation := Falkara.Translation.instanceEquationOf? (← Lean.getEnv) functor
    | return .error (Refusal.render (.noInstanceEquation functor))
  Lean.Meta.forallTelescope (← Lean.getConstInfo equation).type fun binders statement ↦ do
    let some (_, left, right) := statement.eq?
      | return .error (Refusal.render (.noInstanceEquality equation))
    let some value := binders.back? | return .error (Refusal.render (.noInstanceEquality equation))
    let some morphism := binders.pop.back?
      | return .error (Refusal.render (.noInstanceEquality equation))
    let termContext : TermContext := { rules, packageNamespace, unavailable }
    try
      let expected ← shapeOf rules (fuelOf left) left
      let term ← termOf termContext (fuelOf right) (some expected) right
      let parameters := [← binderNameOf morphism, ← binderNameOf value]
      return .ok (Core.Body.freshen [] { parameters, term })
    catch error => return .error error.toMessageData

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

/-- Gives the term of the core that a closed expression of Lean takes at its type, resolving closed
parameter and carrier types on demand. -/
def closedTermOf (context : Elaborate.Context) (packageNamespace : Lean.Name)
    (unavailable : Core.Primitive → Option String) (type term : Lean.Expr) :
    Lean.MetaM Core.Term :=
  termOf {
      rules := context.rules, packageNamespace, unavailable
      typeOf := coreTypeOf context packageNamespace }
    (fuelOf term) (some type) term

end Translator.Lean
