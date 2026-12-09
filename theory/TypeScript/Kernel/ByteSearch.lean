/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.Memory

/-! # Multi-exit cached byte-set traversal lowering for {lit}`recordWriter` -/

public section

namespace Translator.TypeScript

private def optU32 : TypeExpression :=
  .union [.reference (.identifier "Uint32Array") [], .literal .undefined]
private def optNums : TypeExpression :=
  .union [.reference (.identifier "ReadonlyArray") [.keyword .number], .literal .undefined]
private def whenEmit : Expression → List Statement → List Statement
  | .literal (.boolean true), b => b | .literal (.boolean false), _ => [] | c, b => [.ifElse c b []]
private def staticSetSizes? : Expression → Option (List Nat)
  | .asConst (.array xs) | .array xs => some [xs.length] | .parenthesized e => staticSetSizes? e
  | .conditional _ a b => return ((← staticSetSizes? a) ++ (← staticSetSizes? b)).eraseDups
  | _ => none

private def incPos (s : KernelScope) : Statement :=
  .assign (s.name "pos") (.binary .add (s.ref "pos") (nat 1))

private def singleKeySearch (s : KernelScope) : List Statement :=
  let (ref, lt, eq) := (s.ref, Expression.binary .lessThan, Expression.binary .strictEquals)
  let (ne, band, found) := (Expression.binary .strictNotEquals, Expression.binary .and, ref "f0")
  let skip := [s.bind "f0" (method (ref "inp") "indexOf" [ref "k0", ref "pos"]),
    .assign (s.name "pos") (.conditional (.binary .or (lt found (nat 0)) (lt (ref "last") found))
      (ref "last") found)]
  [s.bind "k0" (atZero (ref "set") (nat 0)),
    .whileLoop (band (lt (ref "pos") (ref "lim"))
      (ne (.element (ref "inp") (ref "pos")) (ref "k0"))) [incPos s],
    .ifElse (band (eq (ref "pos") (ref "lim")) (lt (ref "pos") (ref "last"))) skip []]

private def unrolledProbe (s : KernelScope) (n : Nat) : List Statement :=
  let (ref, byte) := (s.ref, Expression.element (s.ref "inp") (s.ref "pos"))
  let ks := (List.range n).map fun i ↦ "k" ++ toString i
  let cond := ks.foldl (fun a k ↦ .binary .and a (.binary .strictNotEquals byte (ref k)))
    (.binary .lessThan (ref "pos") (ref "lim"))
  (ks.zipIdx.map fun (k, i) ↦ s.bind k (atZero (ref "set") (nat i))) ++ [.whileLoop cond [incPos s]]

private def stampProbe (s : KernelScope) (setLen : Expression) : List Statement :=
  let (ref, lt, eq, ne) := (s.ref, Expression.binary .lessThan, Expression.binary .strictEquals,
    Expression.binary .strictNotEquals)
  [.ifElse (eq (ref "marks") (.literal .undefined))
      [.assign (s.name "marks") (allocate "Uint32Array" (nat 256))] [],
    .ifElse (ne (ref "set") (ref "mSet"))
      [.assign (s.name "stmp")
          (.binary .unsignedShiftRight (.binary .add (ref "stmp") (nat 1)) (nat 0)),
        .ifElse (eq (ref "stmp") (nat 0))
          [.expression none (method (ref "marks") "fill" [nat 0]),
            .assign (s.name "stmp") (nat 1)] [],
        .forRange (s.name "j") (nat 0) setLen (nat 1)
          [.assignIndex (ref "marks") (atZero (ref "set") (ref "j")) (ref "stmp")],
        .assign (s.name "mSet") (ref "set")] [],
    .whileLoop (.binary .and (lt (ref "pos") (ref "lim"))
      (ne (.element (ref "marks") (atZero (ref "inp") (ref "pos"))) (ref "stmp"))) [incPos s]]

private def sharedCacheSkip (s : KernelScope) (setLen : Expression) : Statement :=
  let (ref, lt, le, eq) := (s.ref, Expression.binary .lessThan, Expression.binary .lessEqual,
    Expression.binary .strictEquals)
  let (hit, fnd) := (ref "hit", ref "fnd")
  let enc := Expression.binary .add (.conditional (lt fnd (nat 0)) (ref "end") fnd) (nat 1)
  let sto := Expression.conditional (ref "fits") hit
    (.conditional (le hit (nat 4294967295)) hit (nat 0))
  let dec := Expression.binary .subtract hit (nat 1)
  let body := [s.bind "k" (atZero (ref "set") (ref "j")),
    .mutable (s.name "hit") (atZero (ref "memo") (ref "k")),
    .ifElse (le hit (ref "pos"))
      [s.bind "fnd" (method (ref "inp") "indexOf" [ref "k", ref "pos"]),
        .assign (s.name "hit") enc, .assignIndex (ref "memo") (ref "k") sto] [],
    .ifElse (lt dec (ref "min")) [.assign (s.name "min") dec] []]
  .ifElse (.binary .and (eq (ref "pos") (ref "lim")) (lt (ref "pos") (ref "last")))
    [.ifElse (eq (ref "memo") (.literal .undefined))
        [.assign (s.name "memo") (allocate "Uint32Array" (nat 256))] [],
      .mutable (s.name "min") (ref "last"), .forRange (s.name "j") (nat 0) setLen (nat 1) body,
      .assign (s.name "pos") (ref "min")] []

private def dispatchSearch (s : KernelScope) (sizes? : Option (List Nat)) : List Statement :=
  let sizeIs := fun n ↦ Expression.binary .strictEquals (s.ref "sLen") (nat n)
  let setLen := match sizes? with | some [n] => nat n | _ => s.ref "sLen"
  let probe : Nat → List Statement
    | 0 => [.assign (s.name "pos") (s.ref "last")] | 1 => singleKeySearch s
    | n => if n ≤ 4 then unrolledProbe s n else stampProbe s setLen
  let multi := fun body ↦ body ++ [sharedCacheSkip s setLen]
  match sizes? with
  | some [0] => probe 0 | some [1] => singleKeySearch s | some [n] => multi (probe n)
  | some ks =>
    let br := (ks.filter (· != 1)).foldr
      (fun k r ↦ if r.isEmpty then probe k else [.ifElse (sizeIs k) (probe k) r]) []
    if ks.contains 1 then [.ifElse (sizeIs 1) (singleKeySearch s) (multi br)] else multi br
  | none => [.ifElse (sizeIs 1) (singleKeySearch s) (multi [.ifElse (sizeIs 3) (unrolledProbe s 3)
      [.ifElse (sizeIs 2) (unrolledProbe s 2) [.ifElse (sizeIs 4) (unrolledProbe s 4)
        [.ifElse (sizeIs 0) (probe 0) (stampProbe s setLen)]]]])]

/-- Lower {lit}`recordWriter` into a zero-allocation loop with static exit-size specialization,
direct {lit}`indexOf` for single-exit states, unrolled probes for 2..4 keys, a lazy {lit}`O(1)`
stamp table for 5+ keys, and a shared offset-by-one monotone exit cache. -/
def recordWriterBlock (s : KernelScope)
    (probe initial exits decode advance emit record finish : Expression) :
    Option (List Statement) := do
  let (ref, c, lt) := (s.ref, s.bind, Expression.binary .lessThan)
  let tree := layout (s.name "s") initial; let init ← leaves tree initial
  let res ← applyStep finish [tree.value] fun v ↦
    some [.return (.asConst (.array [.binary .divide (ref "used") (nat 3), v]))]
  let (retE?, onFault) : Option Expression × List Statement := match res with
    | [.return r] => (some r, [.return r]) | ss => (none, [.scope ss])
  let failG := fun bad msg ↦ match retE? with
    | some r => Statement.returnWhen bad (.call (ref "fail") [ref "rep", .literal (.string msg), r])
    | none =>
      .ifElse bad (.expression none (.call (ref "fail") [ref "rep", .literal (.string msg)]) :: onFault) []
  let cap := lt (ref "oLen") (.binary .add (ref "used") (nat 3))
  let sizes? ← applyStep exits [tree.value] (fun set ↦ some [.return set]) >>= fun
    | [.return set] => some (staticSetSizes? set) | _ => some none
  let tailOnly := sizes? == some [0]
  let (needMemo, needMarks) := match sizes? with
    | none => (true, true) | some ks => (ks.any (· ≥ 2), ks.any (· ≥ 5))
  let (pD, pE) := if tailOnly then ([], nat 0) else s.atom "probe" probe
  let trans ← applyStep decode [tree.value, ref "pos", ref "byte"] fun ev ↦ do
    let (eD, eE) := s.atom "ev" ev; let args := [tree.value, ref "pos", eE]
    let step ← applyStep advance args (updateState tree)
    let writes ← recordStores s record args
    let put ← applyStep emit args fun ok ↦
      some (whenEmit ok (failG cap "record capacity" :: writes))
    return eD ++ put ++ wrapBlock step ++ (if tailOnly then [] else [incPos s])
  let loop : List Statement ← if tailOnly then
      pure [.ifElse (lt (nat 0) (ref "end"))
        ([c "pos" (.binary .subtract (ref "end") (nat 1)),
          c "byte" (atZero (ref "inp") (ref "pos"))] ++ trans) []]
    else do
      let search ← applyStep exits [tree.value] fun set ↦ do
        let nl := Expression.binary .add (ref "pos") pE
        let hdr := [c "set" set] ++
          (match sizes? with | some [_] => [] | _ => [c "sLen" (.member (ref "set") "length")]) ++
          [c "nl" nl, c "lim" (.conditional (lt (ref "nl") (ref "last")) (ref "nl") (ref "last"))]
        return hdr ++ dispatchSearch s sizes?
      pure [.whileLoop (lt (ref "pos") (ref "end"))
        ([Statement.ifElse (lt (ref "pos") (ref "last")) search [],
          c "byte" (atZero (ref "inp") (ref "pos"))] ++ trans)]
  let memoD : List Statement := if needMemo then
    [c "fits" (lt (ref "end") (nat 4294967295)),
      .mutable (s.name "memo") (.literal .undefined) (some optU32)] else []
  let markD : List Statement := if needMarks then
    [.mutable (s.name "marks") (.literal .undefined) (some optU32),
      .mutable (s.name "stmp") (nat 0),
      .mutable (s.name "mSet") (.literal .undefined) (some optNums)] else []
  let idxD : List Statement := if tailOnly then [] else
    [c "last" (.binary .subtract (ref "end") (nat 1))] ++ memoD ++ markD ++
      [Statement.mutable (s.name "pos") (nat 0)]
  let exec := [c "end" (.member (ref "inp") "length")] ++ idxD ++
    init.map (fun (n, v) ↦ Statement.mutable n v) ++ [Statement.mutable (s.name "used") (nat 0),
      failG (anyCall (ref "bad") [[ref "inp"], [ref "snk"]]) "fixed ordinary buffer",
      failG (overlapExpr (ref "inp") (ref "snk")) "overlapping views",
      c "oLen" (.member (ref "snk") "length")] ++ loop ++ onFault
  return seamHelpers s false false retE?.isSome ++ pD ++
    [.return (.arrow [] (recordWriterParameters s.name) .inline none (.block exec))]

end Translator.TypeScript
