/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.ByteSearch
public import TypeScript.Kernel.RowWriter

/-! # Lowering bounded numeric folds and owned buffers

Thin facade dispatching each bounded {lit}`Kernel` combinator to its dedicated lowering module. -/

public section

namespace Translator.TypeScript

/-- The bounded loops recognized by the target. The builder receives only its index. -/
inductive Kernel where
  /-- Increasing indices with a fixed stride. -/
  | range
  /-- A while loop with an upper bound on its iterations. -/
  | boundedWhile
  /-- A bounded loop returning an observation of its final state. -/
  | whileResult
  /-- Transform a private binary64 accumulator by rows. -/
  | float64Rows
  /-- Search directly for the next byte that can change the state. -/
  | byteExits
  /-- Search for any byte active in the current state. -/
  | byteSet
  /-- Append triple records during a byte-set traversal. -/
  | byteRecords
  /-- A binary64 writer scanning input rows. -/
  | denseRows
  /-- A binary64 writer scanning resettable scratch rows. -/
  | scatterRows
  /-- Run a writer on fresh arrays and observe completed writes. -/
  | writtenCells
  /-- Prepare a transducer with a checked word sink. -/
  | recordWriter
  /-- Run a record writer with fresh storage. -/
  | writtenWords
  /-- Groups of bounded read-modify-write steps over an owned signed-word table. -/
  | scatterInt32
  /-- A fresh typed buffer initialized at each index. -/
  | build (constructor : String)
  deriving Repr, BEq

/-- Number of value arguments in the corresponding Lean combinator. -/
def Kernel.arity : Kernel → Nat
  | .range | .whileResult | .byteExits | .float64Rows | .denseRows => 5
  | .byteSet => 6
  | .writtenWords => 3
  | .byteRecords | .scatterRows => 7
  | .recordWriter => 8
  | .writtenCells | .boundedWhile => 4
  | .scatterInt32 => 9
  | .build _ => 2

/-- Instantiate one loop as a block. All step results are evaluated before any state local is
overwritten, so a product update can exchange fields or read a field written by another lane. -/
def Kernel.block? (kernel : Kernel) (args : List Expression) : Option (List Statement) := do
  let source := String.join (args.map Expression.print)
  let prefixName ← freshPrefix source 0 (source.length + 1)
  let s : KernelScope := ⟨prefixName⟩
  let localName := s.name
  let ref := s.ref
  let c := s.bind
  let one := nat 1
  let fuelTest := fun condition ↦
    let available := Expression.binary .lessThan (nat 0) (ref "fuel")
    match condition with
    | .literal (.boolean true) => available
    | _ => .binary .and available condition
  match kernel, args with
  | .byteSet, [bytes, probe, initial, exits, advance, finish] =>
    byteSetBlock s bytes probe initial exits advance (.fold finish)
  | .byteRecords, [bytes, probe, initial, exits, advance, emit, record] =>
    byteSetBlock s bytes probe initial exits advance (.collect emit record)
  | .recordWriter, [probe, initial, exits, decode, advance, emit, record, finish] =>
    let body ← byteSetBlock s (ref "input") probe initial exits advance (.into decode emit record finish)
    return [.return (.arrow [] (recordWriterParameters localName) .inline none (.block body))]
  | .writtenWords, [writer, input, capacity] =>
    return [c "writer" writer, c "input" input, c "sink" (allocate "Uint32Array" capacity),
      .expression none (.call (ref "writer") [ref "input", ref "sink", .arrow [] [] .inline none (.block [])]),
      .return (ref "sink")]
  | .denseRows, [rows, width, extent, read, step] =>
    writerBlock s rows width step (.inl (extent, read))
  | .scatterRows, [rows, width, work, updates, index, value, step] =>
    writerBlock s rows width step (.inr (work, updates, index, value))
  | .writtenCells, [writer, source, length, work] =>
    return [c "writer" writer, c "source" source, c "out" (allocate "Float64Array" length),
      c "work" (allocate "Float64Array" work),
      .expression none (.call (ref "writer") [ref "source", ref "out", ref "work",
        .arrow [] [] .inline none (.block [])]), .return (ref "out")]
  | .float64Rows, [length, rows, initial, prepare, step] =>
    let lane := ref "i"
    let destination := ref "out"
    let cells := fun body ↦ Statement.forRange (localName "i") (nat 0) (ref "n") one body
    let store := fun value ↦ Statement.assignIndex destination lane value
    let previous := Expression.binary .coalesce (.element destination lane) (nat 0)
    let runRow ← applyStep prepare [ref "row"] fun value ↦ do
      let tree := layout (localName "arg") value
      let components ← leaves tree value
      let bindings := components.map fun (name, e) ↦ Statement.constant none false name none e
      let update ← applyStep step [tree.value, previous, lane] fun v ↦ some [store v]
      let rowLocal := fun (test : Expression) ↦ match test with
        | .identifier name => components.any (·.1 == name)
        | _ => false
      return bindings ++ rowLoops cells rowLocal 4 update
    return [c "n" length, c "rows" rows, c "initial" initial,
      c "out" (allocate "Float64Array" (ref "n")),
      cells [store (ref "initial")], .forRange (localName "row") (nat 0) (ref "rows") one runRow,
      .return destination]
  | .byteExits, [bytes, initial, exitByte, advance, finish] =>
    let tree := layout (localName "s") initial
    let init ← leaves tree initial
    let [.return byte] ← applyStep exitByte [tree.value] (fun v ↦ some [.return v]) | none
    let body ← applyStep advance [tree.value, ref "found"] (updateState tree)
    let result ← applyStep finish [tree.value] fun v ↦ some [.return v]
    let search := c "found" (method (ref "bytes") "indexOf" [byte, ref "cursor"])
    let step := .ifElse (.binary .lessThan (ref "found") (nat 0))
      [.assign (localName "cursor") (ref "end")]
      ([.scope body, .assign (localName "cursor") (.binary .add (ref "found") one)])
    return [c "bytes" bytes, c "end" (.member (ref "bytes") "length"),
      .mutable (localName "cursor") (nat 0)] ++ init.map (fun (name, v) ↦ .mutable name v) ++
      [.whileLoop (.binary .lessThan (ref "cursor") (ref "end")) [search, step]] ++ observe result
  | .scatterInt32, [size, groups, budget, initial, start, active, address, update, finish] =>
    let tree := layout (localName "s") initial
    let initializers ← leaves tree initial
    let startBody ← applyStep start [tree.value, ref "i"] (updateState tree)
    let [.return condition] ← applyStep active [tree.value] (fun v ↦ some [.return v]) | none
    let index ← applyStep address [tree.value] fun v ↦ some [.assign (localName "addr") v]
    let writes ← applyStep update [tree.value, ref "old"] <| branchValue fun result ↦ do
      let (before, word, state) ← match result, tree with
        | .asConst (.array [word, state]), _ => some ([], word, state)
        | .call .., .scalar _ => some ([c "change" result],
            .element (ref "change") (nat 0), .element (ref "change") one)
        | _, _ => none
      return before ++ [c "word" word] ++ (← updateState tree state) ++
        [.assignIndex (ref "out") (ref "addr") (ref "word")]
    let result ← applyStep finish [tree.value, ref "out"] fun v ↦ some [.return v]
    let setup := match index with
      | [.assign _ v] => [c "addr" v]
      | _ => [.mutable (localName "addr") (nat 0), .scope index]
    let inner := [.assign (localName "fuel") (.binary .subtract (ref "fuel") one)] ++ setup ++
      [c "old" (.binary .coalesce (.element (ref "out") (ref "addr")) (nat 0))] ++ writes
    let outer := [.scope startBody, .mutable (localName "fuel") (ref "budget"),
      .whileLoop (fuelTest condition) inner]
    return [c "out" (allocate "Int32Array" size),
      c "groups" groups, c "budget" budget] ++
      initializers.map (fun (name, v) ↦ .mutable name v) ++
      [.forRange (localName "i") (nat 0) (ref "groups") one outer] ++ observe result
  | .build constructor, [size, element] =>
    let index := ref "i"
    let body ← applyStep element [index] fun v ↦ some [.assignIndex (ref "out") index v]
    return [c "n" size, c "out" (allocate constructor (ref "n")),
      .forRange (localName "i") (nat 0) (ref "n") one body, .return (ref "out")]
  | .range, [_, stop, _, initial, f]
  | .boundedWhile, [stop, initial, _, f]
  | .whileResult, [stop, initial, _, f, _] =>
    let tree := layout (localName "s") initial
    let initializers ← leaves tree initial
    let decls := initializers.map fun (name, value) ↦ Statement.mutable name value
    let store := updateState tree
    match kernel, args with
    | .range, [start, _, stride, _, _] =>
      let body ← applyStep f [tree.value, ref "i"] store
      let bound := match stride with
        | .literal (.number (_ + 1)) => ref "stop"
        | _ => .conditional (.binary .lessThan (nat 0) (ref "stride")) (ref "stop") (nat 0)
      return [c "start" start, c "stop" stop, c "stride" stride] ++ decls ++
        [.forRange (localName "i") (ref "start") bound (ref "stride") body, .return tree.value]
    | .boundedWhile, [_, _, test, _] | .whileResult, [_, _, test, _, _] =>
      let [.return condition] ← applyStep test [tree.value] fun v ↦ some [.return v] | none
      let body ← applyStep f [tree.value] store
      let result ← match kernel, args with
        | .whileResult, [_, _, _, _, finish] =>
          applyStep finish [tree.value] fun v ↦ some [.return v]
        | _, _ => some [.return tree.value]
      return [.mutable (localName "fuel") stop] ++ decls ++
        [.whileLoop (fuelTest condition)
          (.assign (localName "fuel") (.binary .subtract (ref "fuel") one) :: body)] ++ observe result
    | _, _ => none
  | _, _ => none

end Translator.TypeScript
