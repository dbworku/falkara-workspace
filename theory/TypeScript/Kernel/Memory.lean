/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.Inline

/-! # Foreign view signatures, memory-safety guards, and checked row writers -/

@[expose] public section

namespace Translator.TypeScript

/-- Binary64/binary32 readonly sample view type. -/
def sampleViewType : TypeExpression :=
  .union [.reference (.identifier "Float32Array") [], .reference (.identifier "Float64Array") []]

/-- Optional fault callback type, with or without a numeric operand. -/
def reportType (withOp : Bool) : TypeExpression :=
  let ps := Parameter.mk (.identifier "reason") (some (.keyword .string)) ::
    (if withOp then [.mk (.identifier "operand") (some (.keyword .number))] else [])
  .union [.function [] ps (.keyword .void), .literal .undefined]

/-- Host parameters for checked binary64 dense and scatter row writers. -/
def floatWriterParameters (name : String → String) : List Parameter :=
  let (vw, p) := (TypeExpression.reference (.identifier "Float64Array") [],
    fun k ty ↦ Parameter.mk (.identifier (name k)) (some ty))
  [p "src" sampleViewType, p "out" vw, p "scr" vw, p "rep" (reportType true)]

/-- Host parameters for the zero-copy checked record writer. -/
def recordWriterParameters (name : String → String) : List Parameter :=
  let p := fun k ty ↦ Parameter.mk (.identifier (name k)) (some ty)
  [p "inp" (.reference (.identifier "Uint8Array") []),
    p "snk" (.reference (.identifier "Uint32Array") []), p "rep" (reportType false)]

/-- Byte-range overlap predicate for two {lit}`ArrayBufferView` values. -/
def overlapExpr (a b : Expression) : Expression :=
  let (lt, band) := (Expression.binary .lessThan, Expression.binary .and)
  let bef := fun x y ↦ lt (.member x "byteOffset")
    (.binary .add (.member y "byteOffset") (.member y "byteLength"))
  band (.binary .strictEquals (.member a "buffer") (.member b "buffer"))
    (band (lt (nat 0) (.member a "byteLength"))
      (band (lt (nat 0) (.member b "byteLength")) (band (bef a b) (bef b a))))

/-- Cold seam helpers for view brand/resizability, optional overlap, and fault dispatch. -/
def seamHelpers (s : KernelScope) (withOp multiPair retRes : Bool) : List Statement :=
  let vw := TypeExpression.reference (.identifier "ArrayBufferView") []
  let pV := fun n ↦ Parameter.mk (.identifier n) (some vw)
  let bad := Expression.binary .or
    (.not (method (.symbol (.global "ArrayBuffer")) "isView" [.identifier "v"]))
    (method (.symbol (.global "Reflect")) "get"
      [.member (.symbol (.global "ArrayBuffer")) "prototype", .literal (.string "resizable"),
        .member (.identifier "v") "buffer"])
  let repP := Parameter.mk (.identifier "rep") (some (reportType withOp))
  let (rep, msg) := (Expression.identifier "rep", Expression.identifier "m")
  let chk := Statement.ifElse (.binary .strictEquals rep (.literal .undefined))
    [.throwError (.construct (.symbol (.global "RangeError")) [msg])] []
  let (tps, ps, body) := if withOp then
      ([], [repP, .mk (.identifier "m") (some (.keyword .string)),
          .mk (.identifier "v") (some (.keyword .number))],
        [chk, .return (.call rep [msg, .identifier "v"])])
    else if retRes then
      ([.mk .inferred "T" none none], [repP, .mk (.identifier "m") (some (.keyword .string)),
          .mk (.identifier "r") (some (.reference (.identifier "T") []))],
        [chk, .expression none (.call rep [msg]), .return (.identifier "r")])
    else ([], [repP, .mk (.identifier "m") (some (.keyword .string))],
        [chk, .expression none (.call rep [msg])])
  [s.bind "bad" (.arrow [] [pV "v"] .inline none (.expression bad))] ++
    (if multiPair then [s.bind "ov" (.arrow [] [pV "a", pV "b"] .inline none
      (.expression (overlapExpr (.identifier "a") (.identifier "b"))))] else []) ++
    [s.bind "fail" (.arrow tps ps .inline none (.block body))]

/-- Disjunction of a predicate call across expressions. -/
def anyCall (fn : Expression) : List (List Expression) → Expression
  | [] => .literal (.boolean false) | [xs] => .call fn xs
  | xs :: rs => .binary .or (.call fn xs) (anyCall fn rs)
/-- Return via {lit}`fail` with an operand whenever {lit}`bad` holds. -/
def guardFail (s : KernelScope) (bad : Expression) (msg : String) (op : Expression) : Statement :=
  .returnWhen bad (.call (s.ref "fail") [s.ref "rep", .literal (.string msg), op])
/-- Positive infinity sentinel for invalid capacity bounds. -/
def posInf : Expression := .member (.symbol (.global "Number")) "POSITIVE_INFINITY"

/-- Compute hoisted minimum output capacity, folding safe literal dimensions at compile time. -/
def outputNeed (s : KernelScope) (rows width : Expression) : List Statement × Expression :=
  let (le, band) := (Expression.binary .lessEqual, Expression.binary .and)
  match rows, width with
  | .literal (.number r), .literal (.number w) =>
    ([], if r * w ≤ 9007199254740991 then nat (r * w) else posInf)
  | _, _ =>
    let safe := fun e ↦ method (.symbol (.global "Number")) "isSafeInteger" [e]
    let tot := Expression.binary .multiply rows width
    let ok := band (le (nat 0) rows) (band (safe rows)
      (band (le (nat 0) width) (band (safe width) (safe tot))))
    ([s.bind "need" (.conditional ok tot posInf)], s.ref "need")

/-- Compute hoisted minimum scratch capacity, folding safe literals at compile time. -/
def scratchNeed (s : KernelScope) (work width : Expression) : List Statement × Expression :=
  let (le, band) := (Expression.binary .lessEqual, Expression.binary .and)
  match work, width with
  | .literal (.number k), .literal (.number w) =>
    ([], if w ≤ k && k ≤ 9007199254740991 then nat k else posInf)
  | _, _ =>
    let ok := band (le (nat 0) work)
      (band (method (.symbol (.global "Number")) "isSafeInteger" [work]) (le width work))
    ([s.bind "scrNeed" (.conditional ok work posInf)], s.ref "scrNeed")

/-- Evaluate all three record fields before storing word 0, splitting conditional triples. -/
def recordStores (s : KernelScope) (record : Expression) (args : List Expression) :
    Option (List Statement) := applyStep record args <| branchValue fun v ↦ do
  let ref := s.ref
  let (before, a, b, c) := match v with
    | .asConst (.array [a, .asConst (.array [b, c])]) => ([], a, b, c)
    | _ => ([s.bind "rec" v], .element (ref "rec") (nat 0),
        .element (.element (ref "rec") (nat 1)) (nat 0),
        .element (.element (ref "rec") (nat 1)) (nat 1))
  let (d0, aE) := s.atom "w0" a; let (d1, bE) := s.atom "w1" b; let (d2, cE) := s.atom "w2" c
  let atW := fun i ↦ Expression.binary .add (ref "used") (nat i)
  return before ++ d0 ++ d1 ++ d2 ++
    [.assignIndex (ref "snk") (ref "used") aE, .assignIndex (ref "snk") (atW 1) bE,
      .assignIndex (ref "snk") (atW 2) cE, .assign (s.name "used") (atW 3)]

/-- Lower a dense or scatter-add binary64 row writer into a reusable checked host function. -/
def writerBlock (s : KernelScope) (rows width step : Expression)
    (plan : Sum (Expression × Expression) (Expression × Expression × Expression × Expression)) :
    Option (List Statement) := do
  let (ref, c, le, lt, band, add) := (s.ref, s.bind, Expression.binary .lessEqual,
    Expression.binary .lessThan, Expression.binary .and, Expression.binary .add)
  let (rD, rE) := s.atom "rows" rows; let (wD, wE) := s.atom "width" width
  let (nD, needE) := outputNeed s rE wE; let gBad := fun b m ↦ guardFail s b m (nat 0)
  let (row, lane, src, out, scr) := (ref "row", ref "i", ref "src", ref "out", ref "scr")
  let buildUpd := fun (carry : Bool) ↦ applyStep step [ref "acc", ref "delta"] <|
    branchValue fun pair ↦ do
      let (prep, nxt, val, ok) := match pair with
        | .asConst (.array [a, .asConst (.array [b, k])]) => ([], a, b, k)
        | _ => let tl := Expression.element (ref "pair") (nat 1)
               ([c "pair" pair], .element (ref "pair") (nat 0),
                .element tl (nat 0), .element tl (nat 1))
      let (cD, cellE) := s.atom "cell" val
      let chk := match ok with
        | .literal (.boolean true) => [] | k => [guardFail s (.not k) "invalid cell" cellE]
      return prep ++ (if carry then [c "next" nxt] else []) ++ cD ++ chk ++
        (if carry then [.assign (s.name "acc") (ref "next")] else []) ++
        [.assignIndex out (add (ref "base") lane) cellE]
  let rawUpd ← buildUpd false
  let carry := (Statement.printBlock rawUpd).contains (s.name "acc")
  let upd ← if carry then buildUpd true else pure rawUpd
  let scan := fun cnt b ↦ (if carry then [Statement.mutable (s.name "acc") (nat 0)] else []) ++
    [.forRange (s.name "i") (nat 0) cnt (nat 1) b]
  let (params, multi, views, ovChk, checks, body) ← match plan with
    | .inl (extent, read) => do
      let loop ← applyStep read [src, row, lane] fun d ↦ some (c "delta" d :: upd)
      let group ← applyStep extent [src, row] fun val ↦ do
        match val, wE with
        | .literal (.number e), .literal (.number w) | .numeral e 0, .literal (.number w) =>
          if e ≤ w then
            return scan (nat e) loop ++ (if e < w then
              [.expression none (method out "fill"
                [nat 0, add (ref "base") (nat e), add (ref "base") wE])] else [])
        | _, _ => pure ()
        let cnt := ref "cnt"
        return [c "ext" val, c "cnt" (math "trunc" [ref "ext"]),
          guardFail s (.not (band (le (nat 0) cnt) (le cnt wE))) "invalid extent" (ref "ext")] ++
          scan cnt loop ++ [.ifElse (lt cnt wE) [.expression none (method out "fill"
            [nat 0, add (ref "base") cnt, add (ref "base") wE])] []]
      pure ([], false, [[src], [out]], overlapExpr src out, [], group)
    | .inr (work, updates, address, value) => do
      let (kD, kE) := s.atom "work" work; let (uD, uE) := s.atom "upd" updates
      let (sD, sNeed) := scratchNeed s kE wE
      let put ← applyStep value [src, row, ref "j"] fun v ↦
        some [.assignIndex scr (ref "slot") (add (atZero scr (ref "slot")) v)]
      let sc ← applyStep address [src, row, ref "j"] fun v ↦ some
        ([c "slot" (math "floor" [v]),
          gBad (.not (band (le (nat 0) (ref "slot")) (lt (ref "slot") kE))) "invalid slot"] ++ put)
      pure (kD ++ uD ++ sD, true, [[src], [out], [scr]],
        anyCall (ref "ov") [[src, out], [src, scr], [out, scr]],
        [gBad (.not (le sNeed (.member scr "length"))) "scratch capacity"],
        [.expression none (method scr "fill" [nat 0, nat 0, kE]),
          .forRange (s.name "j") (nat 0) uE (nat 1) sc] ++
          scan wE (c "delta" (atZero scr lane) :: upd))
  let exec := [gBad (anyCall (ref "bad") views) "fixed ordinary buffer",
      gBad (.not (le needE (.member out "length"))) "output capacity"] ++ checks ++
    [gBad ovChk "overlapping views",
      .forRange (s.name "row") (nat 0) rE (nat 1)
        (c "base" (.binary .multiply row wE) :: body)]
  return rD ++ wD ++ nD ++ params ++ seamHelpers s true multi false ++
    [.return (.arrow [] (floatWriterParameters s.name) .inline none (.block exec))]

end Translator.TypeScript
