module

public import Core.Kernel
import Binding.Effect.ExportTypeScript

/-! # End-to-end kernel lowering fixtures -/

@[expose] public section

namespace Fixture.Nested
open Falkara.Kernel

/-- Mutable loop state with three scalar fields. -/
structure Counts where
  /-- Current count. -/ current : Nat
  /-- Previous count. -/ previous : Nat
  /-- Iterations performed. -/ visits : Nat
export_typescript Counts r"Three scalar counters."
  (current r"Current count.") (previous r"Previous count.") (visits r"Iterations.")
  constructor r"Build three counters."

/-- Exchange fields inside a bounded record fold. -/
def recordFold (n : Nat) : Nat :=
  whileResult n (Counts.mk 1 2 0) (fun s ↦ decide (s.visits < n))
    (fun s ↦ ⟨s.previous, s.current + s.previous, s.visits + 1⟩) (fun s ↦ s.current)
export_typescript recordFold r"Exchange record fields inside a bounded loop."

/-- Nested range fold inside a buffer builder callback. -/
def sums (n : Nat) : FloatArray :=
  buildFloat64Array n fun i ↦ forRangeFold 0 i 1 (0 : Float) fun s j ↦ s + Float.ofNat j
export_typescript sums r"Build an array of triangular numbers."

/-- Nested while loop reading enclosing state and index. -/
def counted (n : Nat) : Nat :=
  forRangeFold 0 n 1 0 fun total i ↦ whileState i total (fun _s ↦ true) (fun s ↦ s + 1)
export_typescript counted r"Count the steps of nested loops."

/-- Nested while result consumed by the enclosing callback. -/
def adjusted (n : Nat) : Nat :=
  forRangeFold 0 n 1 0 fun total i ↦
    let inner := whileState i 0 (fun _s ↦ true) (fun x ↦ x + 1); total + inner + 2
export_typescript adjusted r"Add the adjusted inner result at each index."

/-- Named local decoder inlined at a recordWriter callback site. -/
def decoded (limit : Nat) : RecordWriter :=
  let decoder := fun (s : Nat × Nat) (pos : Nat) (b : UInt8) ↦ UInt32.ofNat (s.1 + pos + b.toNat)
  recordWriter 1 (0, limit) (fun _s ↦ #[9]) decoder (fun s _pos w ↦ (s.1 + w.toNat, s.2))
    (fun _s _pos _w ↦ true) (fun s pos w ↦ (w, UInt32.ofNat s.1, UInt32.ofNat pos))
    (fun s ↦ UInt32.ofNat s.1)
export_typescript decoded r"Prepare a record writer with a local decoder."

/-- Dense Q11 coverage row writer whose conditional step splits with zero tuple alloc. -/
def q11Dense (rows width : Nat) : Float64Writer :=
  let s := width + 1
  denseRows rows width (fun src r ↦ src.get (r * s + width)) (fun src r l ↦ src.get (r * s + l))
    fun acc d ↦ let v3 := acc + d; let cl := min v3.abs 2048.0
      bif isInt32 v3 then (v3, Float.ofNat (((wordOfFloat (255.0 * cl + 1024.0)) >>> 11).toNat), true)
      else let raw := trunc (0.5 + (255.0 / 2048.0) * cl)
           (v3, raw, decide (0.0 ≤ raw) && decide (raw ≤ 255.0))
export_typescript q11Dense r"Scan Q11 coverage rows without conditional tuple allocation."

/-- Scatter-add Q11 coverage row writer with shared conditional step splitting. -/
def q11Scatter (rows width work crossings : Nat) : Float64Writer :=
  let s := 2 * crossings
  scatterRows rows width work crossings (fun src r j ↦ src.get (r * s + j))
    (fun src r j ↦ src.get (r * s + crossings + j))
    fun acc d ↦ let v3 := acc + d; let cl := min v3.abs 2048.0
      bif isInt32 v3 then (v3, Float.ofNat (((wordOfFloat (255.0 * cl + 1024.0)) >>> 11).toNat), true)
      else let raw := trunc (0.5 + (255.0 / 2048.0) * cl)
           (v3, raw, decide (0.0 ≤ raw) && decide (raw ≤ 255.0))
export_typescript q11Scatter r"Scatter-add and scan Q11 coverage rows without tuple allocation."

/-- Packed forward-boundary record writer over a DFA table and per-row exit table. -/
def forwardWriter (ordinary : Uint32Array) (exitsTable : Array (Array UInt8))
    (rowBits rowMask probe : Nat) : RecordWriter :=
  let mW := UInt32.ofNat rowMask; let bW := UInt32.ofNat rowBits
  recordWriter probe (0, 0, (0 : Int32)) (fun s ↦ exitsTable.getD (s.1 / 256) #[])
    (fun s _pos b ↦ ordinary.get (s.1 + b.toNat))
    (fun s pos ev ↦
      let cl := mW < ev; let v7 := (ev >>> bW).toNat
      let mix := (UInt32.ofNat (v7 - 2)).toInt32 ^^^ (UInt32.ofNat (s.2.1 + pos)).toInt32
      let h := bif cl && 1 < v7 && s.2.1 < pos then
        (UInt32.ofNat ((s.2.2 * 31).toUInt32.toNat + mix.toUInt32.toNat)).toInt32 else s.2.2
      ((ev &&& mW).toNat, bif cl then pos else s.2.1, h))
    (fun s pos ev ↦ mW < ev && 1 < (ev >>> bW).toNat && s.2.1 < pos)
    (fun s pos ev ↦ (UInt32.ofNat ((ev >>> bW).toNat - 2), UInt32.ofNat s.2.1, UInt32.ofNat pos))
    (fun s ↦ s.2.2.toUInt32)
export_typescript forwardWriter r"Scan forward boundaries into a checked word sink."

end Fixture.Nested
