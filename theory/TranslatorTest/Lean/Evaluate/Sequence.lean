module

meta import Lean.Elab.Term
meta import Translator.Lean.Evaluate
meta import Translator.Target.Effect.Declaration.Value
meta import TypeScript.Print
import Translation

/-!
# Sequence

The module defines the checks of the values of sequences that the kernel of Lean reduces
expressions to: a list and a string longer than the fuel of the levels of an evaluation, an array
of bytes and an array of floats, empty, of literals, and of more elements than that fuel, each with
the expression of TypeScript that writes it, which names a built-in object after
{lit}`globalThis` outside a module, and an array of bytes that the kernel cannot reduce,
which takes a reason.

## Implementation Notes

The checks compare the values with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

public section

namespace Checks

/-- The list that the checks evaluate, longer than the fuel of the levels of an evaluation. -/
def naturals : List Nat := List.range 300

/-- The string that the checks evaluate, longer than the fuel of the levels of an evaluation. -/
def text : String := "Lorem ipsum dolor sit amet, consectetur adipiscing elit, sed do \
  eiusmod tempor incididunt ut labore et dolore magna aliqua. Ut enim ad minim veniam, quis \
  nostrud exercitation ullamco laboris nisi ut aliquip ex ea commodo consequat. Duis aute irure \
  dolor in reprehenderit in voluptate velit esse cillum dolore eu fugiat nulla pariatur."

/-- The empty array of bytes that the checks evaluate. -/
def noBytes : ByteArray := ByteArray.empty

/-- The array of bytes of literals that the checks evaluate. -/
def bytes : ByteArray := ⟨#[0, 1, 255]⟩

/-- The array of bytes that the checks evaluate, longer than the fuel of the levels of an
evaluation. -/
def table : ByteArray := ⟨((List.range 600).map Nat.toUInt8).toArray⟩

/-- The array of floats of literals that the checks evaluate. -/
def floats : FloatArray := ⟨#[1.5, 0.25]⟩

/-- The array of bytes that the checks cannot evaluate, as the kernel never unfolds it. -/
opaque hidden : ByteArray

end Checks

/--
info: [300, 299, 334]
-/
#guard_msgs in
#eval show Lean.MetaM (List Nat) from do
  match Translator.Lean.Evaluate.valueOf (← Lean.getEnv) .anonymous ``Checks.naturals 256
      (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Nat))
      (Lean.mkConst ``Checks.naturals),
    Translator.Lean.Evaluate.valueOf (← Lean.getEnv) .anonymous ``Checks.text 256
      (Lean.mkConst ``String) (Lean.mkConst ``Checks.text) with
  | .ok (.array elements), .ok (.string text) =>
    let some (.natural last) := elements.getLast? | Lean.throwError "no natural"
    return [elements.length, last, text.length]
  | _, _ => Lean.throwError "no list or no string"

/--
info: globalThis.Uint8Array.from([])
---
info: globalThis.Uint8Array.from([0, 1, 255])
---
info: globalThis.Float64Array.from([1.5, 0.25])
---
info: 600, last 87
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let environment ← Lean.getEnv
  for (name, type) in [(``Checks.noBytes, ``ByteArray), (``Checks.bytes, ``ByteArray),
      (``Checks.floats, ``FloatArray)] do
    match Translator.Lean.Evaluate.valueOf environment .anonymous name 256 (Lean.mkConst type)
        (Lean.mkConst name) with
    | .ok value => Lean.logInfo (Translator.Effect.initializerOf value).print
    | .error refusal => Lean.logError refusal.render
  match Translator.Lean.Evaluate.valueOf environment .anonymous ``Checks.table 256
      (Lean.mkConst ``ByteArray) (Lean.mkConst ``Checks.table) with
  | .ok (.typedArray _ elements) =>
    let some (.integer _ last) := elements.getLast? | Lean.throwError "no byte"
    Lean.logInfo m!"{elements.length}, last {last}"
  | _ => Lean.throwError "no array of bytes"

/--
error: `Checks.hidden` has no value in TypeScript, as `ByteArray` has none.
---
error: `Checks.bytes` has no translation, as reading it takes more steps than its depth and the unfoldings of the translator allow.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let environment ← Lean.getEnv
  [(``Checks.hidden, 256), (``Checks.bytes, 0)].forM fun (name, fuel) ↦
    match Translator.Lean.Evaluate.valueOf environment .anonymous name fuel
        (Lean.mkConst ``ByteArray) (Lean.mkConst name) with
    | .ok _ => pure ()
    | .error refusal => Lean.logError refusal.render
