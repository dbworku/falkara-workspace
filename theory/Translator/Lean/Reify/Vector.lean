/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Specification
public import Lean.Meta.Basic

import Lean.Meta.Eval
import Translator.Lean.Evaluate
import Translator.Lean.Term

/-!
# Vector

The module defines the reading of a vector of a primitive or of a function: the tree of the term
that its closed declaration gives, and the value that the kernel of Lean computes for it, the
values of its first three elements where it is a stream or a sequence, its result where it is a
computation of the model of Effect, and the results of its prefixes of every count up to four where
it is a stream in that model, as a vector of such a stream gives its elements and then fails within
four elements, so that the results tell the order of the effects and the element at which the
stream fails, and the prefixes of every count of steps up to four where it is a resumption or a
resumption in that model, so that they tell the step at which the resumption gives its result or
fails.

## Implementation Notes

A stream never ends, so a vector compares a prefix of it, of three elements, as a vector repeats
a value from its third element on, and a sequence that ends before takes its every element.

The kernel of Lean unfolds no rounding of a float to an integer, which Lean declares opaque, so the
compiled code of Lean computes a vector of a list of floats, by {lit}`evalExpr`, which is
{lit}`unsafe` and which an {lit}`opaque` declaration implements, as the initializers of
{lit}`Translator.Lean.Source` are.
-/

public section

namespace Translator.Lean

/-- Gives the floats that the compiled code of Lean computes for a closed expression of a list of
floats, as {lit}`evalExpr` does. -/
unsafe def evaluateFloatsUnsafe (expression : Lean.Expr) : Lean.MetaM (List Float) :=
  Lean.Meta.evalExpr (List Float) (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Float))
    expression

/-- Gives the floats that the compiled code of Lean computes for a closed expression of a list of
floats, which {name}`evaluateFloatsUnsafe` implements. -/
@[implemented_by evaluateFloatsUnsafe]
opaque evaluateFloats : Lean.Expr → Lean.MetaM (List Float)

/-- Gives the term of the core that the declaration of a vector gives and the value that the kernel
of Lean computes for it, given the namespace of the theory of the package whose functions the term
applies, or the anonymous name for a vector of a primitive, which applies none, and the declaration,
or refuses with the reason where the declaration has no value or the kernel computes none. -/
def reifyVector (packageNamespace declaration : Lean.Name)
    (unavailable : Core.Primitive → Option String := fun _ ↦ none)
    (typeOf : Lean.Expr → Lean.MetaM (Option Core.TypeTerm) := fun _ ↦ return none) :
    Lean.MetaM (Core.Term × Core.Expected) := do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let information ← Lean.getConstInfo declaration
  let some value := information.value?
    | Lean.throwError (Refusal.render (.noValue declaration information.type))
  let termContext : TermContext := { rules, packageNamespace, unavailable, typeOf }
  let term ← termOf termContext (fuelOf value) (some information.type) value
  let expression := Lean.mkConst declaration
  let expected ← match information.type with
    | .app (.app (.const former _) _) _ =>
      -- A stream in the model of Effect gives the results of its prefixes up to four elements,
      -- and a resumption its prefixes up to four steps.
      match Falkara.Translation.formerOf? rules former with
      | some .monadicStream =>
        pure (Evaluate.prefixResultsOf environment packageNamespace declaration unfoldingDepth
          information.type expression 4 |>.map Core.Expected.prefixes)
      | some .resumption =>
        pure (Evaluate.resumptionPrefixesOf environment packageNamespace declaration
          unfoldingDepth information.type expression 4 |>.map Core.Expected.resumptionPrefixes)
      | _ => pure (Evaluate.valueOf environment packageNamespace declaration unfoldingDepth
        information.type expression |>.map Core.Expected.value)
    | .app (.app (.app (.const former _) _) _) _ =>
      -- A computation of the model of Effect gives its result, and a resumption in the model the
      -- results of its prefixes up to four steps.
      match Falkara.Translation.formerOf? rules former with
      | some .reader =>
        pure (Evaluate.resultOf environment packageNamespace declaration unfoldingDepth
          information.type expression
          (Evaluate.literalOf environment packageNamespace declaration unfoldingDepth) |>.map
            Core.Expected.result)
      | some .monadicResumption =>
        pure (Evaluate.resumptionPrefixesOf environment packageNamespace declaration
          unfoldingDepth information.type expression 4 |>.map Core.Expected.resumptionPrefixes)
      | _ => pure (Evaluate.valueOf environment packageNamespace declaration unfoldingDepth
        information.type expression |>.map Core.Expected.value)
    | .app (.const former _) element =>
      if Falkara.Translation.formerOf? rules former == some .stream ||
          Falkara.Translation.formerOf? rules former == some .sequence then
        pure (Evaluate.prefixOf environment packageNamespace declaration unfoldingDepth
          information.type expression 3 |>.map Core.Expected.prefix)
      -- The kernel unfolds no rounding of a float to an integer, so the compiled code of Lean
      -- computes a list of floats.
      else if Falkara.Translation.formerOf? rules former == some .array &&
          (element.constName?.bind (Falkara.Translation.formerOf? rules ·)) == some .float then
        return (term, .value (.array ((← evaluateFloats expression).map .float)))
      else pure (Evaluate.valueOf environment packageNamespace declaration unfoldingDepth
        information.type expression |>.map Core.Expected.value)
    | type => pure (Evaluate.valueOf environment packageNamespace declaration unfoldingDepth
        type expression |>.map Core.Expected.value)
  match expected with
  | .ok expected => return (term, expected)
  | .error refusal => Lean.throwError refusal.render

end Translator.Lean
