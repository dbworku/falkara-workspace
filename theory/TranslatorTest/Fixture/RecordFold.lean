module

public import Core.Kernel
import Binding.Effect.ExportTypeScript

/-! # A bounded fold over a named record -/

@[expose] public section

namespace Fixture.RecordFold

open Falkara.Kernel

/-- Mutable loop state with three independently observable scalar fields. -/
structure Counts where
  /-- Most recent count. -/
  current : Nat
  /-- Count from the preceding iteration. -/
  previous : Nat
  /-- Number of iterations performed. -/
  visits : Nat

export_typescript Counts r"Three scalar counters."
  (current r"Most recent count.") (previous r"Previous count.") (visits r"Iterations performed.")
  constructor r"Build three counters from their fields."

/-- Exchange fields and increment the iteration count in a named record. -/
def recordFold (n : Nat) : Nat :=
  whileResult n (Counts.mk 1 2 0) (fun s ↦ decide (s.visits < n))
    (fun s ↦ ⟨s.previous, s.current + s.previous, s.visits + 1⟩)
    (fun s ↦ s.current)

export_typescript recordFold r"Exchange record fields inside a bounded loop."

end Fixture.RecordFold
