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

/-- A dense row writer whose conditional fast/slow step must split without tuple allocation. -/
def q11Dense (rows width : Nat) : Float64Writer :=
  let stride := width + 1
  denseRows rows width (fun src row ↦ src.get (row * stride + width))
    (fun src row lane ↦ src.get (row * stride + lane))
    (fun acc delta ↦
      let v3 := acc + delta
      bif isInt32 v3 then
        let clamped := min v3.abs 2048.0
        let alpha := Float.ofNat (((wordOfFloat (255.0 * clamped + 1024.0)) >>> 11).toNat)
        (v3, alpha, true)
      else
        let clamped := min v3.abs 2048.0
        let raw := trunc (0.5 + (255.0 / 2048.0) * clamped)
        (v3, raw, decide (0.0 ≤ raw) && decide (raw ≤ 255.0)))

export_typescript q11Dense r"Scan Q11 coverage rows with a branch-split fast/slow step."

/-- A scatter-add row writer whose conditional fast/slow step splits without tuple allocation. -/
def q11Scatter (rows width work crossings : Nat) : Float64Writer :=
  let stride := 2 * crossings
  scatterRows rows width work crossings
    (fun src row j ↦ src.get (row * stride + j))
    (fun src row j ↦ src.get (row * stride + crossings + j))
    (fun acc delta ↦
      let v3 := acc + delta
      bif isInt32 v3 then
        let clamped := min v3.abs 2048.0
        let alpha := Float.ofNat (((wordOfFloat (255.0 * clamped + 1024.0)) >>> 11).toNat)
        (v3, alpha, true)
      else
        let clamped := min v3.abs 2048.0
        let raw := trunc (0.5 + (255.0 / 2048.0) * clamped)
        (v3, raw, decide (0.0 ≤ raw) && decide (raw ≤ 255.0)))

export_typescript q11Scatter r"Scatter-add and scan Q11 coverage rows without tuple allocation."

/-- A packed forward-boundary record writer over a DFA table and per-row exit table. -/
def forwardWriter (ordinary : Uint32Array) (exitsTable : Array (Array UInt8))
    (rowBits rowMask probe : Nat) : RecordWriter :=
  let rowMaskW := UInt32.ofNat rowMask
  let rowBitsW := UInt32.ofNat rowBits
  recordWriter probe (0, 0, (0 : Int32))
    (fun s ↦ exitsTable.getD (s.1 / 256) #[])
    (fun s _pos b ↦ ordinary.get (s.1 + b.toNat))
    (fun s pos event ↦
      let nextRow := (event &&& rowMaskW).toNat
      let closes := rowMaskW < event
      let v7 := (event >>> rowBitsW).toNat
      let emitted := closes && 1 < v7 && s.2.1 < pos
      let nextStart := bif closes then pos else s.2.1
      let mix := (UInt32.ofNat (v7 - 2)).toInt32 ^^^ (UInt32.ofNat (s.2.1 + pos)).toInt32
      let nextHash := bif emitted then
        (UInt32.ofNat ((s.2.2 * 31).toUInt32.toNat + mix.toUInt32.toNat)).toInt32
      else s.2.2
      (nextRow, nextStart, nextHash))
    (fun s pos event ↦
      rowMaskW < event && 1 < (event >>> rowBitsW).toNat && s.2.1 < pos)
    (fun s pos event ↦
      (UInt32.ofNat ((event >>> rowBitsW).toNat - 2), UInt32.ofNat s.2.1, UInt32.ofNat pos))
    (fun s ↦ s.2.2.toUInt32)

export_typescript forwardWriter r"Scan forward boundaries into a checked word sink."

end Fixture.Nested
