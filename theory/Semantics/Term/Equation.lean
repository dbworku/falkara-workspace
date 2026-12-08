/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Term

import Mathlib.Algebra.Field.Rat
import all Semantics.Primitive
import all Semantics.Signature

/-!
# Equation

The module states the equations of the meaning of a term that the certificate rewrites by, each of
which holds by definition.

## Implementation Notes

Lean generates no equations for {name}`Translator.Core.Term.denote`, as it fails to split the
patterns of a structure at a structure and at a record, so the module states them, and a proof
rewrites by them, or simplifies by them, where it would otherwise state what the meaning unfolds to.
-/

@[expose] public section

namespace Translator.Core

variable (interpretation : Interpretation) (context : Context) {name declared : String}
  {primitive : Primitive} {term first second : Term} {arguments : List Term}
  {fields typeFields : Option (String × String)} {members : List (String × Term)}
  {reference expected : Reference} {result : Option TypeTerm} {binders : List Binder}
  {type domain codomain firstType secondType record : SemanticType}
  {domains restDomains : SemanticTypes} {declaredFields : Context}

/-- A pair means the pair of the meanings of its components. -/
@[simp] theorem Term.denote_pair :
    Term.denote interpretation context (.pair fields first second)
      (.product typeFields firstType secondType) = (if fields = typeFields then do
        let firstValue ← Term.denote interpretation context first firstType
        let secondValue ← Term.denote interpretation context second secondType
        return fun values ↦ (firstValue values, secondValue values) else none) := rfl

/-- A function means the function of its binders that its body means. -/
@[simp] theorem Term.denote_lambda :
    Term.denote interpretation context (.lambda binders term result) (.function domains codomain) =
      denoteBinders interpretation.types
        (fun extended codomain ↦ Term.denote interpretation extended term codomain) context binders
        domains codomain := rfl

/-- A structure means the structure of the meanings of its fields. -/
@[simp] theorem Term.denote_construct_named :
    Term.denote interpretation context (.construct reference none members) (.named expected) =
      (if reference = expected then do
        let interpreted ← interpretation.structure? expected
        let fieldValues ← Term.denoteFields interpretation context members interpreted.fields
        return fun values ↦ interpreted.make (fieldValues values) else none) := rfl

/-- A primitive means its meaning applied to its arguments. -/
@[simp] theorem Term.denote_primitive :
    Term.denote interpretation context (.primitive primitive arguments) type =
      (if primitive = .rationalLiteral then
        match arguments, type with
        | [.natural value], .rational =>
          some fun _ ↦ (Primitive.denote.{0} .rationalLiteral).down value
        | _, _ => none
      else do
        let inferred ← primitive.inferTypes? interpretation context arguments
        let ⟨domains, operation⟩ ← primitive.signature? interpretation inferred type
        Term.denoteApplied interpretation context arguments domains type fun _ ↦ operation) := rfl

/-- Fields mean the meaning of the first, by its name, before those of the rest. -/
@[simp] theorem Term.denoteFields_cons :
    Term.denoteFields interpretation context ((name, first) :: members)
      ((declared, type) :: declaredFields) =
      (if name = declared then do
        let firstValue ← Term.denote interpretation context first type
        let restValue ← Term.denoteFields interpretation context members declaredFields
        return fun values ↦ (firstValue values, restValue values) else none) := rfl

/-- Fields mean the record of the first, by its name, before those of the rest. -/
@[simp] theorem Term.denoteRecord_cons :
    Term.denoteRecord interpretation context ((name, first) :: members)
      (.recordCons declared type record) = (if name = declared then do
        let firstValue ← Term.denote interpretation context first type
        let restValue ← Term.denoteRecord interpretation context members record
        return fun values ↦ (firstValue values, restValue values) else none) := rfl

/-- No binders mean the meaning of the body. -/
@[simp] theorem denoteBinders_nil (types : Types) (body) :
    denoteBinders types body context [] .nil codomain = body context codomain := rfl

/-- Binders bind the argument of the first by its pattern before the rest. -/
@[simp] theorem denoteBinders_cons (types : Types) (body) (binder : Binder) (rest : List Binder) :
    denoteBinders types body context (binder :: rest) (.cons domain restDomains) codomain =
      if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, binding⟩ ← binder.pattern.extend? types domain context
        let restValue ← denoteBinders types body extended rest restDomains codomain
        return fun values argument ↦ restValue (binding (argument, values))) else none := rfl

/-- A conditional with a denoting test and identical branches means its branch. -/
theorem Term.denote_booleanCond_same (i : Interpretation) (c : Context) (test branch : Term)
    (type : SemanticType) {predicate} (known : test.denote i c .boolean = some predicate) :
    (Term.primitive .booleanCond [test, branch, branch]).denote i c type =
      branch.denote i c type := by
  change (do
    let p ← test.denote i c .boolean
    let a ← branch.denote i c type
    let b ← branch.denote i c type
    pure fun ρ ↦ cond (p ρ) (a ρ) (b ρ)) = _
  rw [known]
  cases branch.denote i c type with
  | none => rfl
  | some value =>
    exact congrArg some (funext fun env ↦ Bool.cond_self (predicate env) (value env))

/-- A pure computation applies the monad's unit to the value at each environment. -/
theorem Term.denote_monadPure (i : Interpretation) (c : Context) (term : Term)
    (type : SemanticType) :
    (Term.primitive .monadPure [term]).denote i c (.monadic type) =
      (term.denote i c type).map fun value env ↦ i.monadInstance.pure (value env) := by
  change (do
    let value ← term.denote i c type
    pure fun env ↦ i.monadInstance.pure (value env)) = _
  cases term.denote i c type <;> rfl

/-- A canonical rational literal denotes the rational number in every context. -/
theorem Term.denote_ofRat (i : Interpretation) (c : Context) (q : Rat) :
    (Term.ofRat q).denote i c .rational = some (fun _ => q) := by
  have signs : (if q.num < 0 then -((q.num.natAbs : Nat) : Rat)
      else (q.num.natAbs : Rat)) = (q.num : Rat) := by
    cases q.num <;> simp
  have reduced := Rat.num_div_den q
  by_cases den : q.den = 1 <;> by_cases sign : q.num < 0 <;>
    simp only [Term.ofRat, den, sign, ↓reduceIte]
  · change some (fun _ : c.Denotation i.types => - (q.num.natAbs : Rat)) = _
    apply congrArg (fun r : Rat => some (fun _ : c.Denotation i.types => r))
    exact (by simpa [sign] using signs : - (q.num.natAbs : Rat) = q.num).trans
      (by simpa [den] using reduced)
  · change some (fun _ : c.Denotation i.types => (q.num.natAbs : Rat)) = _
    apply congrArg (fun r : Rat => some (fun _ : c.Denotation i.types => r))
    exact (by simpa [sign] using signs : (q.num.natAbs : Rat) = q.num).trans
      (by simpa [den] using reduced)
  · change some (fun _ : c.Denotation i.types => - ((q.num.natAbs : Rat) / q.den)) = _
    apply congrArg (fun r : Rat => some (fun _ : c.Denotation i.types => r))
    rw [← neg_div, (by simpa [sign] using signs : - (q.num.natAbs : Rat) = q.num)]
    exact reduced
  · change some (fun _ : c.Denotation i.types => (q.num.natAbs : Rat) / q.den) = _
    apply congrArg (fun r : Rat => some (fun _ : c.Denotation i.types => r))
    rw [(by simpa [sign] using signs : (q.num.natAbs : Rat) = q.num)]
    exact reduced

end Translator.Core
