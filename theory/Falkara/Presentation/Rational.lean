/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

/-!
# Rational

The module defines the checked quotient of two rational numbers, which is none where the divisor
is 0, and otherwise the quotient, the number whose product with the divisor is the dividend.

## Implementation Notes

The rational numbers divide every number by 0 and give 0, so the module states the checked
quotient in the namespace `Rat`, as Mathlib would take it, by the division of the rational numbers
where the divisor is not 0, and states the quotient as well without that convention, which a target
that has no such convention implements.

The module builds on the rational numbers of the core of Lean alone, whose division Mathlib takes
as its own, as the rules of a translator import the module and so bring no notation of Mathlib into
the reading of the theory of another package.
-/

@[expose] public section

namespace Rat

/-- The quotient of two rational numbers, and none where the divisor is 0. -/
def div? (dividend divisor : Rat) : Option Rat :=
  if divisor = 0 then none else some (dividend / divisor)

/-- The quotient by 0 is none. -/
theorem div?_zero (dividend : Rat) : div? dividend 0 = none := by
  simp [div?]

/-- The quotient by a divisor other than 0 is the quotient of the rational numbers. -/
theorem div?_of_ne_zero (dividend : Rat) {divisor : Rat} (nonzero : divisor ≠ 0) :
    div? dividend divisor = some (dividend / divisor) := by
  simp [div?, nonzero]

/-- A quotient is the number whose product with the divisor is the dividend, where the divisor is
not 0. -/
theorem div?_eq_some_iff {dividend divisor quotient : Rat} :
    div? dividend divisor = some quotient ↔ divisor ≠ 0 ∧ quotient * divisor = dividend := by
  unfold div?
  split
  · simp_all
  · simp only [Option.some.injEq, ne_eq]
    constructor
    · rintro rfl
      exact ⟨‹_›, Rat.div_mul_cancel ‹_›⟩
    · rintro ⟨nonzero, rfl⟩
      exact Rat.mul_div_cancel nonzero

end Rat
