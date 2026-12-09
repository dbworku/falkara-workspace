/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.ByteSearch

/-! # Lowering bounded numeric folds and owned buffers -/

public section

namespace Translator.TypeScript

/-- Bounded loop combinators lowered directly into imperative TypeScript statements. -/
inductive Kernel where
  /-- Increasing indices with a fixed stride. -/ | range
  /-- Bounded while loop returning its final state. -/ | boundedWhile
  /-- Bounded while loop returning a projection of its final state. -/ | whileResult
  /-- Transform a private binary64 accumulator by rows. -/ | float64Rows
  /-- Binary64 writer scanning input rows. -/ | denseRows
  /-- Binary64 writer scanning resettable scratch rows. -/ | scatterRows
  /-- Run a binary64 writer on fresh arrays. -/ | writtenCells
  /-- Prepare a byte-set transducer with a checked word sink. -/ | recordWriter
  /-- Run a record writer on fresh word storage. -/ | writtenWords
  /-- Grouped read-modify-write steps over a fresh signed-word table. -/ | scatterInt32
  /-- Fresh typed buffer initialized at each index. -/ | build (constructor : String)
  deriving Repr, BEq

/-- Short identifier for register and rule snapshots. -/
def Kernel.label : Kernel → String
  | .range => "forRangeFold" | .boundedWhile => "whileState" | .whileResult => "whileResult"
  | .float64Rows => "foldFloat64Rows" | .denseRows => "denseRows" | .scatterRows => "scatterRows"
  | .writtenCells => "writtenCells" | .recordWriter => "recordWriter"
  | .writtenWords => "writtenWords" | .scatterInt32 => "scatterInt32"
  | .build ctor => "build" ++ ctor

/-- Number of value arguments in the corresponding Lean combinator. -/
def Kernel.arity : Kernel → Nat
  | .range | .whileResult | .float64Rows | .denseRows => 5
  | .writtenWords => 3 | .scatterRows => 7 | .recordWriter => 8
  | .writtenCells | .boundedWhile => 4 | .scatterInt32 => 9 | .build _ => 2

/-- Instantiate one loop as a block with scalarized state and zero-allocation inner loops. -/
def Kernel.block? (kernel : Kernel) (args : List Expression) : Option (List Statement) := do
  let source := String.join (args.map Expression.print)
  let s : KernelScope := ⟨← freshPrefix source 0 (source.length + 1)⟩
  let (name, ref, c, one) := (s.name, s.ref, s.bind, nat 1)
  let fuelTest := fun cond ↦
    let av := Expression.binary .lessThan (nat 0) (ref "fuel")
    match cond with | .literal (.boolean true) => av | _ => .binary .and av cond
  let noop := Expression.arrow [] [] .inline none (.block [])
  match kernel, args with
  | .recordWriter, [probe, init, exits, dec, adv, emit, rec, fin] =>
    recordWriterBlock s probe init exits dec adv emit rec fin
  | .writtenWords, [writer, input, cap] =>
    let (wD, wE) := s.atom "w" writer; let (iD, iE) := s.atom "i" input
    return wD ++ iD ++ [c "snk" (allocate "Uint32Array" cap),
      .expression none (.call wE [iE, ref "snk", noop]), .return (ref "snk")]
  | .denseRows, [rows, width, extent, read, step] =>
    writerBlock s rows width step (.inl (extent, read))
  | .scatterRows, [rows, width, work, updates, index, value, step] =>
    writerBlock s rows width step (.inr (work, updates, index, value))
  | .writtenCells, [writer, src, length, work] =>
    let (wD, wE) := s.atom "w" writer; let (sD, sE) := s.atom "s" src
    return wD ++ sD ++ [c "out" (allocate "Float64Array" length),
      c "wrk" (allocate "Float64Array" work),
      .expression none (.call wE [sE, ref "out", ref "wrk", noop]), .return (ref "out")]
  | .float64Rows, [length, rows, init, prepare, step] =>
    let (nD, nE) := s.atom "n" length; let (rD, rE) := s.atom "rows" rows
    let (iD, iE) := s.atom "init" init; let (lane, dst) := (ref "i", ref "out")
    let cells := fun body ↦ Statement.forRange (name "i") (nat 0) nE one body
    let runRow ← applyStep prepare [ref "row"] fun val ↦ do
      let tree := layout (name "arg") val; let cs ← leaves tree val
      let upd ← applyStep step [tree.value, atZero dst lane, lane] fun v ↦
        some [.assignIndex dst lane v]
      let stable := fun | Expression.identifier n => cs.any (·.1 == n) | _ => false
      return cs.map (fun (n, e) ↦ .constant none false n none e) ++ rowLoops cells stable 4 upd
    return nD ++ rD ++ iD ++ [c "out" (allocate "Float64Array" nE),
      .expression none (method dst "fill" [iE]),
      .forRange (name "row") (nat 0) rE one runRow, .return dst]
  | .scatterInt32, [size, groups, budget, init, start, active, address, update, finish] =>
    let (gD, gE) := s.atom "g" groups; let (bD, bE) := s.atom "b" budget
    let tree := layout (name "s") init; let inits ← leaves tree init
    let startB ← applyStep start [tree.value, ref "i"] (updateState tree)
    let [.return cond] ← applyStep active [tree.value] (fun v ↦ some [.return v]) | none
    let idx ← applyStep address [tree.value] fun v ↦ some [.assign (name "addr") v]
    let writes ← applyStep update [tree.value, ref "old"] <| branchValue fun res ↦ do
      let (pre, w, st) ← match res, tree with
        | .asConst (.array [w, st]), _ => some ([], w, st)
        | .call .., .scalar _ =>
          some ([c "ch" res], .element (ref "ch") (nat 0), .element (ref "ch") one)
        | _, _ => none
      return pre ++ [c "w" w] ++ (← updateState tree st) ++
        [.assignIndex (ref "out") (ref "addr") (ref "w")]
    let res ← applyStep finish [tree.value, ref "out"] fun v ↦ some [.return v]
    let setup := match idx with
      | [.assign _ v] => [c "addr" v] | _ => [.mutable (name "addr") (nat 0), .scope idx]
    let inner := [.assign (name "fuel") (.binary .subtract (ref "fuel") one)] ++ setup ++
      [c "old" (atZero (ref "out") (ref "addr"))] ++ writes
    let outer := wrapBlock startB ++ [.mutable (name "fuel") bE, .whileLoop (fuelTest cond) inner]
    return [c "out" (allocate "Int32Array" size)] ++ gD ++ bD ++
      inits.map (fun (n, v) ↦ .mutable n v) ++
      [.forRange (name "i") (nat 0) gE one outer] ++ observe res
  | .build ctor, [size, element] =>
    let (nD, nE) := s.atom "n" size
    let body ← applyStep element [ref "i"] fun v ↦ some [.assignIndex (ref "out") (ref "i") v]
    return nD ++ [c "out" (allocate ctor nE), .forRange (name "i") (nat 0) nE one body,
      .return (ref "out")]
  | .range, [start, stop, stride, init, f] =>
    let (aD, aE) := s.atom "a" start; let (bD, bE) := s.atom "b" stop
    let (dD, dE) := s.atom "d" stride; let tree := layout (name "s") init
    let decls := (← leaves tree init).map fun (n, v) ↦ Statement.mutable n v
    let body ← applyStep f [tree.value, ref "i"] (updateState tree)
    let bound := match stride with
      | .literal (.number (_ + 1)) => bE
      | _ => .conditional (.binary .lessThan (nat 0) dE) bE (nat 0)
    return aD ++ bD ++ dD ++ decls ++ [.forRange (name "i") aE bound dE body, .return tree.value]
  | .boundedWhile, [stop, init, test, f] | .whileResult, [stop, init, test, f, _] =>
    let tree := layout (name "s") init
    let decls := (← leaves tree init).map fun (n, v) ↦ Statement.mutable n v
    let [.return cond] ← applyStep test [tree.value] (fun v ↦ some [.return v]) | none
    let body ← applyStep f [tree.value] (updateState tree)
    let res ← match kernel, args with
      | .whileResult, [_, _, _, _, fin] => applyStep fin [tree.value] fun v ↦ some [.return v]
      | _, _ => some [.return tree.value]
    return [.mutable (name "fuel") stop] ++ decls ++
      [.whileLoop (fuelTest cond)
        (.assign (name "fuel") (.binary .subtract (ref "fuel") one) :: body)] ++ observe res
  | _, _ => none

end Translator.TypeScript
