/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.Inline

/-! # Memory-safety guards and atomic typed-buffer stores

Every borrowed typed-array view crossing a foreign writer seam passes through this module.
Centralizing view brand checks, non-resizability checks, half-open byte-interval disjointness,
positive safe-integer capacity bounds, and atomic triple writes ensures that every writer enforces
the exact same memory-safety contract. -/

public section

namespace Translator.TypeScript

/-- Construct a {lit}`RangeError` throw statement for unchecked caller faults. -/
def checkedError (message : String) : Statement :=
  .throwError (.construct (.symbol (.global "RangeError")) [.literal (.string message)])

/-- Emit a fault exit that throws {lit}`RangeError` when {lit}`report` is absent, or reports the
reason and runs the caller's exit statements otherwise. -/
def faultExit (s : KernelScope) (message : String) (operand : Option Expression)
    (after : List Statement) : List Statement :=
  let reportArgs := match operand with
    | some op => [.literal (.string message), op]
    | none => [.literal (.string message)]
  let notify := match operand with
    | some _ => Statement.return (.call (s.ref "report") reportArgs)
    | none => Statement.expression none (.call (s.ref "report") reportArgs)
  [.ifElse (.binary .strictEquals (s.ref "report") (.literal .undefined))
      [checkedError message] [],
    notify] ++ after

/-- Branch to a fault exit whenever {lit}`bad` evaluates to true. -/
def guardFault (s : KernelScope) (bad : Expression) (message : String)
    (operand : Option Expression) (after : List Statement) : Statement :=
  .ifElse bad (faultExit s message operand after) []

/-- Half-open byte-interval overlap test across typed views of arbitrary element width.
Empty views touch no bytes even when their offset falls inside a larger view. -/
def overlaps (a b : Expression) : Expression :=
  let size := fun v ↦ Expression.member v "byteLength"
  let start := fun v ↦ Expression.member v "byteOffset"
  let beforeEnd := fun x y ↦ Expression.binary .lessThan (start x) (.binary .add (start y) (size y))
  .binary .and (.binary .strictEquals (.member a "buffer") (.member b "buffer"))
    (.binary .and (size a) (.binary .and (size b) (.binary .and (beforeEnd a b) (beforeEnd b a))))

/-- Require a genuine typed-array view backed by a fixed-length ordinary {lit}`ArrayBuffer`.
The intrinsic {lit}`ArrayBuffer.prototype.resizable` getter brand-checks the backing store across
realms (throwing {lit}`TypeError` on {lit}`SharedArrayBuffer` or spoofed buffers) and rejects
resizable {lit}`ArrayBuffer` instances whose length could shrink mid-loop. -/
def requireFixedOrdinaryView (s : KernelScope) (view : Expression) (operand : Option Expression)
    (after : List Statement) : Statement :=
  let isView := method (.symbol (.global "ArrayBuffer")) "isView" [view]
  let isResizable := method (.symbol (.global "Reflect")) "get"
    [.member (.symbol (.global "ArrayBuffer")) "prototype", .literal (.string "resizable"),
      .member view "buffer"]
  guardFault s (.binary .or (.not isView) isResizable) "fixed ordinary buffer" operand after

/-- Positive safe-integer bound test for a {lit}`rows * width` destination slice.
Negating the positive conjunction rejects {lit}`NaN`, negatives, non-integers, overflow beyond
{lit}`Number.MAX_SAFE_INTEGER`, and undersized views in one branch. -/
def badOutputCapacity (out rows width : Expression) : Expression :=
  let total := Expression.binary .multiply rows width
  let safe := fun e ↦ method (.symbol (.global "Number")) "isSafeInteger" [e]
  .not (.binary .and (.binary .lessEqual (nat 0) rows)
    (.binary .and (safe rows)
      (.binary .and (.binary .lessEqual (nat 0) width)
        (.binary .and (safe width)
          (.binary .and (safe total) (.binary .lessEqual total (.member out "length")))))))

/-- Positive safe-integer bound test for a resettable scratch area of size {lit}`work >= width`.
Negating the positive conjunction rejects {lit}`NaN` (which would skip {lit}`fill` and expose
stale scratch cells), negatives, non-integers, and undersized scratch views. -/
def badScratchCapacity (scratch work width : Expression) : Expression :=
  let isSafe := method (.symbol (.global "Number")) "isSafeInteger" [work]
  .not (.binary .and (.binary .lessEqual (nat 0) work)
    (.binary .and isSafe
      (.binary .and (.binary .lessEqual width work)
        (.binary .lessEqual work (.member scratch "length")))))

/-- Evaluate all three fields of a record before storing its first word, splitting conditional
triples into branches so no intermediate tuple is allocated. -/
def recordStores (s : KernelScope) (record : Expression) (args : List Expression) :
    Option (List Statement) := applyStep record args <| branchValue fun v ↦ do
  let ref := s.ref
  let (before, a, b, c) := match v with
    | .asConst (.array [a, .asConst (.array [b, c])]) => ([], a, b, c)
    | _ => ([s.bind "record" v], .element (ref "record") (nat 0),
        .element (.element (ref "record") (nat 1)) (nat 0),
        .element (.element (ref "record") (nat 1)) (nat 1))
  let atWord := fun i ↦ Expression.binary .add (ref "used") (nat i)
  return before ++ [s.bind "firstWord" a, s.bind "secondWord" b, s.bind "thirdWord" c,
    .assignIndex (ref "out") (ref "used") (ref "firstWord"),
    .assignIndex (ref "out") (atWord 1) (ref "secondWord"),
    .assignIndex (ref "out") (atWord 2) (ref "thirdWord"),
    .assign (s.name "used") (atWord 3)]

end Translator.TypeScript
