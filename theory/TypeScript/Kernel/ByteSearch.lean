/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.Memory

/-! # Multi-exit cached byte-set traversal lowering

Lowers {lit}`foldByteSet`, {lit}`byteRecords`, and {lit}`recordWriter` using:
1. Lazy {lit}`Uint32Array(256)` cache allocation storing offset-by-one hits ({lit}`hit + 1`),
   so zero unconditionally represents an absent entry even at cursor zero;
2. Direct {lit}`indexOf` without cache allocation for single-exit states;
3. Fully unrolled scalar probes and cache refreshes for 2, 3, and 4 exit bytes;
4. An {lit}`O(1)` lazy stamp-table probe for 5 or more exit bytes. -/

public section

namespace Translator.TypeScript

/-- Observation mode for a byte-set traversal. -/
inductive ByteObservation where
  /-- Fold to a scalar or product observation of the final state. -/
  | fold (finish : Expression)
  /-- Collect checked word triples into a freshly owned {lit}`Uint32Array`. -/
  | collect (emit record : Expression)
  /-- Write checked word triples into a caller-borrowed disjoint {lit}`Uint32Array` sink. -/
  | into (decode emit record finish : Expression)

private def optionalUint32Array : TypeExpression :=
  .union [.reference (.identifier "Uint32Array") [], .literal .undefined]

private def optionalNumberArray : TypeExpression :=
  .union [.reference (.identifier "ReadonlyArray") [.keyword .number], .literal .undefined]

private def whenEmit (cond : Expression) (body : List Statement) : List Statement :=
  match cond with
  | .literal (.boolean true) => body
  | .literal (.boolean false) => []
  | _ => [.ifElse cond body []]

/-- Emit one offset-by-one cache lookup and update {lit}`least` for a single byte key. -/
private def refreshKey (s : KernelScope) (key : Expression) (slot : String) : List Statement :=
  let ref := s.ref
  let hitName := s.name ("hit" ++ slot)
  let hit := Expression.identifier hitName
  let foundName := s.name ("found" ++ slot)
  let found := Expression.identifier foundName
  let rawHit := Expression.conditional (.binary .lessThan found (nat 0)) (ref "end") found
  let encoded := Expression.binary .add rawHit (nat 1)
  let stored := Expression.conditional (ref "fits") hit
    (.conditional (.binary .lessEqual hit (nat 4294967295)) hit (nat 0))
  let refresh := [
    .constant none false foundName none (method (ref "bytes") "indexOf" [key, ref "pos"]),
    .assign hitName encoded,
    .assignIndex (ref "memo") key stored]
  let decoded := Expression.binary .subtract hit (nat 1)
  [.mutable hitName (atZero (ref "memo") key),
    .ifElse (.binary .lessEqual hit (ref "pos")) refresh [],
    .ifElse (.binary .lessThan decoded (ref "least")) [.assign (s.name "least") decoded] []]

/-- Emit an unrolled scalar probe and unrolled offset-by-one cache refresh for {lit}`n` keys
({lit}`n ∈ {2, 3, 4}`). -/
private def unrolledMultiKey (s : KernelScope) (n : Nat) : List Statement :=
  let ref := s.ref
  let c := s.bind
  let incPos := Statement.assign (s.name "pos") (.binary .add (ref "pos") (nat 1))
  let byte := Expression.element (ref "bytes") (ref "pos")
  let indices := List.range n
  let keyName := fun i ↦ "key" ++ toString i
  let keyDecls := indices.map fun i ↦ c (keyName i) (atZero (ref "set") (nat i))
  let misses := indices.map fun i ↦ Expression.binary .strictNotEquals byte (ref (keyName i))
  let probeCond := misses.foldl (fun acc m ↦ .binary .and acc m)
    (.binary .lessThan (ref "pos") (ref "limit"))
  let ensureMemo := Statement.ifElse (.binary .strictEquals (ref "memo") (.literal .undefined))
    [.assign (s.name "memo") (allocate "Uint32Array" (nat 256))] []
  let refreshes := (indices.map fun i ↦ refreshKey s (ref (keyName i)) (toString i)).flatten
  let cacheSkip := Statement.ifElse
    (.binary .and (.binary .strictEquals (ref "pos") (ref "limit"))
      (.binary .lessThan (ref "pos") (ref "last")))
    ([ensureMemo, .mutable (s.name "least") (ref "last")] ++ refreshes ++
      [.assign (s.name "pos") (ref "least")]) []
  keyDecls ++ [.whileLoop probeCond [incPos], cacheSkip]

/-- Emit a single-exit probe and direct {lit}`indexOf` skip without allocating {lit}`memo`. -/
private def singleKeySearch (s : KernelScope) : List Statement :=
  let ref := s.ref
  let c := s.bind
  let incPos := Statement.assign (s.name "pos") (.binary .add (ref "pos") (nat 1))
  let byte := Expression.element (ref "bytes") (ref "pos")
  let found := ref "found0"
  let directSkip := [
    c "found0" (method (ref "bytes") "indexOf" [ref "key0", ref "pos"]),
    .assign (s.name "pos") (.conditional
      (.binary .or (.binary .lessThan found (nat 0)) (.binary .lessThan (ref "last") found))
      (ref "last") found)]
  [c "key0" (atZero (ref "set") (nat 0)),
    .whileLoop (.binary .and (.binary .lessThan (ref "pos") (ref "limit"))
      (.binary .strictNotEquals byte (ref "key0"))) [incPos],
    .ifElse (.binary .and (.binary .strictEquals (ref "pos") (ref "limit"))
      (.binary .lessThan (ref "pos") (ref "last"))) directSkip []]

/-- Emit an {lit}`O(1)` lazy stamp-table probe and memoized cache refresh for 5 or more exit bytes. -/
private def stampTableSearch (s : KernelScope) : List Statement :=
  let ref := s.ref
  let c := s.bind
  let incPos := Statement.assign (s.name "pos") (.binary .add (ref "pos") (nat 1))
  let byte := atZero (ref "bytes") (ref "pos")
  let ensureMarks := Statement.ifElse (.binary .strictEquals (ref "marks") (.literal .undefined))
    [.assign (s.name "marks") (allocate "Uint32Array" (nat 256))] []
  let rebuildMarks := Statement.ifElse (.binary .strictNotEquals (ref "set") (ref "markSet"))
    [.assign (s.name "stamp")
        (.binary .unsignedShiftRight (.binary .add (ref "stamp") (nat 1)) (nat 0)),
      .ifElse (.binary .strictEquals (ref "stamp") (nat 0))
        [.expression none (method (ref "marks") "fill" [nat 0]),
          .assign (s.name "stamp") (nat 1)] [],
      .forRange (s.name "j") (nat 0) (ref "setLen") (nat 1)
        [.assignIndex (ref "marks") (atZero (ref "set") (ref "j")) (ref "stamp")],
      .assign (s.name "markSet") (ref "set")] []
  let probeLoop := Statement.whileLoop
    (.binary .and (.binary .lessThan (ref "pos") (ref "limit"))
      (.binary .strictNotEquals (.element (ref "marks") byte) (ref "stamp")))
    [incPos]
  let ensureMemo := Statement.ifElse (.binary .strictEquals (ref "memo") (.literal .undefined))
    [.assign (s.name "memo") (allocate "Uint32Array" (nat 256))] []
  let scanBody := c "key" (atZero (ref "set") (ref "j")) :: refreshKey s (ref "key") ""
  let cacheSkip := Statement.ifElse
    (.binary .and (.binary .strictEquals (ref "pos") (ref "limit"))
      (.binary .lessThan (ref "pos") (ref "last")))
    ([ensureMemo, .mutable (s.name "least") (ref "last"),
      .forRange (s.name "j") (nat 0) (ref "setLen") (nat 1) scanBody,
      .assign (s.name "pos") (ref "least")]) []
  [ensureMarks, rebuildMarks, probeLoop, cacheSkip]

/-- Lower a byte-set traversal into a zero-allocation loop with specialized probes and a lazy
offset-by-one monotone exit cache. -/
def byteSetBlock (s : KernelScope) (bytes probe initial exits advance : Expression)
    (output : ByteObservation) : Option (List Statement) := do
  let ref := s.ref
  let c := s.bind
  let tree := layout (s.name "s") initial
  let init ← leaves tree initial
  let inputs := [tree.value, ref "pos", ref "byte"]
  let args := match output with
    | .into .. => [tree.value, ref "pos", ref "event"]
    | _ => inputs
  let step ← applyStep advance args (updateState tree)
  let (setup, publish, finish) ← match output with
    | .fold finish => do
      pure ([], [], observe (← applyStep finish [tree.value] (fun v ↦ some [.return v])))
    | .collect emit record => do
      let writes ← recordStores s record args
      let put ← applyStep emit args (fun v ↦ some (whenEmit v writes))
      pure ([c "out" (allocate "Uint32Array" (.binary .multiply (ref "end") (nat 3))),
        .mutable (s.name "used") (nat 0)], put,
        [.return (method (ref "out") "subarray" [nat 0, ref "used"])])
    | .into _ emit record finish => do
      let result ← applyStep finish [tree.value] fun value ↦ some [
        .return (.asConst (.array [.binary .divide (ref "used") (nat 3), value]))]
      let onFault := observe result
      let writes ← recordStores s record args
      let capacity := Expression.binary .lessThan (ref "outLen") (.binary .add (ref "used") (nat 3))
      let put ← applyStep emit args (fun ok ↦ some (whenEmit ok
        (guardFault s capacity "record capacity" none onFault :: writes)))
      pure ([c "out" (ref "sink"), .mutable (s.name "used") (nat 0),
        requireFixedOrdinaryView s (ref "bytes") none onFault,
        requireFixedOrdinaryView s (ref "out") none onFault,
        guardFault s (overlaps (ref "bytes") (ref "out")) "overlapping views" none onFault,
        c "outLen" (.member (ref "out") "length")],
        put, observe result)
  let incPos := Statement.assign (s.name "pos") (.binary .add (ref "pos") (nat 1))
  let search ← applyStep exits [tree.value] fun set ↦ do
    let sizeIs := fun n ↦ Expression.binary .strictEquals (ref "setLen") (nat n)
    let nextLimit := Expression.binary .add (ref "pos") (ref "probe")
    let clampLimit := Expression.conditional (.binary .lessThan (ref "nextLimit") (ref "last"))
      (ref "nextLimit") (ref "last")
    return [c "set" set, c "setLen" (.member (ref "set") "length"),
      c "nextLimit" nextLimit, c "limit" clampLimit,
      .ifElse (sizeIs 3) (unrolledMultiKey s 3)
        [.ifElse (sizeIs 2) (unrolledMultiKey s 2)
          [.ifElse (sizeIs 1) (singleKeySearch s)
            [.ifElse (sizeIs 4) (unrolledMultiKey s 4)
              [.ifElse (sizeIs 0) [.assign (s.name "pos") (ref "last")]
                (stampTableSearch s)]]]]]
  let process := publish ++ [.scope step, incPos]
  let transition ← match output with
    | .into decode .. => applyStep decode inputs fun event ↦ some (c "event" event :: process)
    | _ => pure process
  return [c "bytes" bytes, c "probe" probe, c "end" (.member (ref "bytes") "length"),
    c "last" (.binary .subtract (ref "end") (nat 1)),
    c "fits" (.binary .lessThan (ref "end") (nat 4294967295)),
    .mutable (s.name "memo") (.literal .undefined) (some optionalUint32Array),
    .mutable (s.name "marks") (.literal .undefined) (some optionalUint32Array),
    .mutable (s.name "stamp") (nat 0),
    .mutable (s.name "markSet") (.literal .undefined) (some optionalNumberArray),
    .mutable (s.name "pos") (nat 0)] ++
    init.map (fun (name, v) ↦ .mutable name v) ++ setup ++
    [.whileLoop (.binary .lessThan (ref "pos") (ref "end"))
      ([.ifElse (.binary .lessThan (ref "pos") (ref "last")) search [],
        c "byte" (atZero (ref "bytes") (ref "pos"))] ++ transition)] ++ finish

end Translator.TypeScript
