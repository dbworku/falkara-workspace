module

public import Core.Kernel
import Binding.Effect.ExportTypeScript

/-! # Composition of bounded numeric loops -/

@[expose] public section

namespace Fixture.Nested

open Falkara.Kernel

/-- Each output lane receives the sum of its inner range. -/
def sums (n : Nat) : FloatArray :=
  buildFloat64Array n fun i ↦
    forRangeFold 0 i 1 (0 : Float) fun sum j ↦ sum + Float.ofNat j

export_typescript sums r"Build an array of triangular numbers."

/-- A while loop in a range callback reads the enclosing state and the current index. -/
def counted (n : Nat) : Nat :=
  forRangeFold 0 n 1 0 fun total i ↦
    whileState i total (fun _state ↦ true) (fun state ↦ state + 1)

export_typescript counted r"Count the steps of nested loops."

/-- A nested result is used by the rest of the enclosing callback. -/
def adjusted (n : Nat) : Nat :=
  forRangeFold 0 n 1 0 fun total i ↦
    let inner := whileState i 0 (fun _state ↦ true) (fun x ↦ x + 1)
    total + inner + 2

export_typescript adjusted r"Add the adjusted inner result at each index."

/-- A named local decoder reads a scalar field of the traversal state. -/
def decoded (limit : Nat) : RecordWriter :=
  let decoder := fun (s : Nat × Nat) (pos : Nat) (byte : UInt8) ↦
    UInt32.ofNat (s.1 + pos + byte.toNat)
  recordWriter 1 (0,limit) (fun _state ↦ #[9]) decoder
    (fun s _pos word ↦ (s.1 + word.toNat, s.2)) (fun _s _pos _word ↦ true)
    (fun s pos word ↦ (word, UInt32.ofNat s.1, UInt32.ofNat pos))
    (fun s ↦ UInt32.ofNat s.1)

export_typescript decoded r"Prepare a record writer with a local decoder."

end Fixture.Nested
