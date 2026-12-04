/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Data.Nat.Notation

import Falkara.Linter

/-!
# Parity

The module defines the parity checker of the tutorial of HOL, a device of one input and one output
whose output at every time holds where an even number of the inputs after the first has held: the
specification, the parity of the inputs, the devices of its implementation, the inverter, the
multiplexer, the register, which powers up storing false, and the device that always gives true,
and the implementation, their composition by its internal lines, and the theorem that every pair of
signals that the implementation relates gives the parity at every time.

## Implementation Notes

A signal is a function from the times, the natural numbers, to the booleans, and a device a
proposition about its signals, which holds where the signals are those that the device relates, as
the tutorial models them, so that the implementation is the conjunction of its devices with every
internal line quantified existentially. The editor draws the same implementation as a diagram of
signals in the mode Circuits: the register is the delay from false, the device that gives true the
constant true, and the multiplexer the derived form of its own.
-/

@[expose] public section

namespace Falkara.Circuits.Parity

/-- The parity of a signal up to a time: whether an even number of its values after the first, up
to the time, hold.

{cite "hol2025tutorial"}[Section 5.2] -/
def parity : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => if f (n + 1) then !parity n f else parity n f

/-- The device that gives true at every time.

{cite "hol2025tutorial"}[Section 5.3] -/
def one (out : ℕ → Bool) : Prop :=
  ∀ t, out t = true

/-- The inverter, which gives the negation of its input at every time, with no delay.

{cite "hol2025tutorial"}[Section 5.3] -/
def inverter (input out : ℕ → Bool) : Prop :=
  ∀ t, out t = !input t

/-- The multiplexer, which gives at every time its first input where its selector holds and its
second where it does not.

{cite "hol2025tutorial"}[Section 5.3] -/
def multiplexer (selector first second out : ℕ → Bool) : Prop :=
  ∀ t, out t = if selector t then first t else second t

/-- The register, which gives false at time 0 and at every later time its input at the time before.

{cite "hol2025tutorial"}[Section 5.3] -/
def register (input out : ℕ → Bool) : Prop :=
  ∀ t, out t = if t = 0 then false else input (t - 1)

/-- The implementation of the parity checker: the parity stored so far in a register, negated by an
inverter and chosen by the input in a multiplexer, and a second multiplexer that gives true at time
0, as a second register of the device that gives true holds false then.

{cite "hol2025tutorial"}[Section 5.3] -/
def implementation (input out : ℕ → Bool) : Prop :=
  ∃ l₁ l₂ l₃ l₄ l₅ : ℕ → Bool,
    inverter l₂ l₁ ∧ multiplexer input l₁ l₂ l₃ ∧ register out l₂ ∧
      one l₄ ∧ register l₄ l₅ ∧ multiplexer l₅ l₃ l₄ out

/-- A signal that holds at time 0 and is negated at every later time where the input holds is the
parity of the input.

{cite "hol2025tutorial"}[Section 5.2] -/
theorem eq_parity (input out : ℕ → Bool) (initial : out 0 = true)
    (next : ∀ t, out (t + 1) = if input (t + 1) then !out t else out t) :
    ∀ t, out t = parity t input
  | 0 => initial
  | t + 1 => by rw [next t, eq_parity input out initial next t, parity]

/-- The output of the implementation holds at time 0 and is negated at every later time where the
input holds.

{cite "hol2025tutorial"}[Section 5.4] -/
theorem implementation_step {input out : ℕ → Bool} (implemented : implementation input out) :
    out 0 = true ∧ ∀ t, out (t + 1) = if input (t + 1) then !out t else out t := by
  obtain ⟨l₁, l₂, l₃, l₄, l₅, inverted, chosen, stored, given, delayed, output⟩ := implemented
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [output 0, delayed 0, given 0]
    rfl
  · rw [output (t + 1), delayed (t + 1), chosen (t + 1), inverted (t + 1), stored (t + 1)]
    simp [given t]

/-- Every pair of signals that the implementation relates gives the parity of the input at every
time.

{cite "hol2025tutorial"}[Section 5.4] -/
theorem correct {input out : ℕ → Bool} (implemented : implementation input out) :
    ∀ t, out t = parity t input :=
  eq_parity input out (implementation_step implemented).1 (implementation_step implemented).2

end Falkara.Circuits.Parity
