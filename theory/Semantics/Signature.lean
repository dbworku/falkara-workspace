/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Interpretation

/-!
# Signature

The module defines the signature of a primitive at the types of a term: the semantic types that the
primitive takes from the types of its arguments, and the semantic types of its parameters with its
meaning at them.

## Implementation Notes

A primitive means the value of Lean that its meaning gives at the types of the term, and a
proposition that stands for a boolean, whether a natural number is at most another, means the
boolean that decides it, as the reading decides again every proposition that stands for a boolean.
An operation of a monad and a stream in a monad mean their values at the monad that the
interpretation gives, with its instance. A list holds a value by the equality of Lean of a string,
a boolean, a character, or a natural number alone, as JavaScript compares array elements by
identity rather than structural equality on rational numbers or other values.
-/

@[expose] public section

namespace Translator.Core

variable (interpretation : Interpretation)

/-- Infers the auxiliary semantic types that a primitive application takes from its arguments, or
none where an argument lacks the expected head type. -/
def Primitive.inferTypes? (context : Context) (op : Primitive) (arguments : List Term) :
    Option (List SemanticType) :=
  let ty := Term.type? interpretation context
  match op, arguments with
  | .optionMap, [_, x] | .optionAny, [_, x] =>
    match ty x with | some (.option a) => some [a] | _ => none
  | .optionMap₂, [_, x, y] =>
    match ty x, ty y with | some (.option a), some (.option b) => some [a, b] | _, _ => none
  | .sumGetRight, [x] => match ty x with | some (.sum a _) => some [a] | _ => none
  | .sumMap, [_, x] => match ty x with | some (.sum _ a) => some [a] | _ => none
  | .arraySize, [x] | .arrayLength, [x] | .arrayEvery, [x, _] | .arrayContains, [x, _]
  | .arrayMap, [_, x] | .arrayFoldl, [_, _, x] =>
    match ty x with | some (.array a) => some [a] | _ => none
  | .streamMap, [_, x] | .streamScan, [_, _, x] | .monadicStreamScan, [_, _, x] =>
    match ty x with | some (.stream a) => some [a] | _ => none
  | .sequenceMap, [_, x] => match ty x with | some (.sequence a) => some [a] | _ => none
  | .resumptionOutputs, [x] => match ty x with | some (.resumption _ b) => some [b] | _ => none
  | .monadicResumptionOutputs, [x] =>
    match ty x with | some (.monadicResumption _ b) => some [b] | _ => none
  | .streamMapAccum, [_, s, x] | .monadicStreamMapAccum, [_, s, x] =>
    match ty s, ty x with | some a, some (.stream b) => some [a, b] | _, _ => none
  | .streamUnfold, [_, s] | .sequenceUnfold, [_, s] | .resumptionUnfold, [_, s]
  | .monadicStreamUnfold, [_, s] | .monadicStreamUnfoldOption, [_, s]
  | .monadicResumptionUnfold, [_, s] => (ty s).map ([·])
  | .computationFail, [x] => (ty x).map ([·])
  | .monadMap, [_, x] | .monadBind, [x, _] =>
    match ty x with | some (.monadic a) => some [a] | _ => none
  | .monadMap₂, [_, x, y] =>
    match ty x, ty y with | some (.monadic a), some (.monadic b) => some [a, b] | _, _ => none
  | .monadicStreamMap, [_, x] =>
    match ty x with | some (.monadicStream a) => some [a] | _ => none
  | _, _ => some []

/-- Reads a fixed numeric signature at the expected result type. Numeric operations take no
inferred type arguments. -/
def Primitive.numericAt? (types : Types) (primitive : Primitive) :
    List SemanticType → (expected : SemanticType) → Option ((domains : SemanticTypes) ×
      domains.Denotation types (expected.Denotation types))
  | [], expected => do
    let ⟨result, domains, op⟩ ← primitive.numericSignature? types
    if h : result = expected then return ⟨domains, h ▸ op⟩ else none
  | _ :: _, _ => none

/-- Gives the parameter types and denotation of a covered primitive other than a rational literal,
given its inferred auxiliary types and its result type. -/
def Primitive.signature? : Primitive → List SemanticType → (result : SemanticType) →
    Option ((domains : SemanticTypes) ×
      domains.Denotation interpretation.types (result.Denotation interpretation.types))
  | .rationalNegate, [], .rational =>
    some ⟨.ofList [.rational], (Primitive.denote.{0} .rationalNegate).down⟩
  | .rationalAdd, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalAdd).down⟩
  | .rationalSubtract, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalSubtract).down⟩
  | .rationalMultiply, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalMultiply).down⟩
  | .rationalDivide, [], .option .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalDivide).down⟩
  | .rationalQuotient, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalQuotient).down⟩
  | .rationalMinimum, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalMinimum).down⟩
  | .rationalMaximum, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalMaximum).down⟩
  | .optionSome, [], .option item =>
    some ⟨.ofList [item], Primitive.denote.{0} .optionSome _⟩
  | .optionNone, [], .option item =>
    some ⟨.nil, Primitive.denote.{0} .optionNone (item.Denotation interpretation.types)⟩
  | .optionMap, [domain], .option codomain =>
    some ⟨.ofList [.unary domain codomain, .option domain], Primitive.denote.{0} .optionMap _ _⟩
  | .optionMap₂, [a, b], .option codomain =>
    some ⟨.ofList [.binary a b codomain, .option a, .option b],
      Primitive.denote.{0} .optionMap₂ _ _ _⟩
  | .optionGetD, [], type =>
    some ⟨.ofList [.option type, type], Primitive.denote.{0} .optionGetD _⟩
  | .optionAny, [item], .boolean =>
    some ⟨.ofList [.unary item .boolean, .option item], Primitive.denote.{0} .optionAny _⟩
  | .sumLeft, [], .sum left right =>
    some ⟨.ofList [left], Primitive.denote.{0} .sumLeft _ (right.Denotation interpretation.types)⟩
  | .sumRight, [], .sum left right =>
    some ⟨.ofList [right], Primitive.denote.{0} .sumRight (left.Denotation interpretation.types) _⟩
  | .sumGetRight, [left], .option right =>
    some ⟨.ofList [.sum left right], Primitive.denote.{0} .sumGetRight _ _⟩
  | .sumMap, [domain], .sum left codomain =>
    some ⟨.ofList [.unary domain codomain, .sum left domain], Primitive.denote.{0} .sumMap _ _ _⟩
  | .booleanTrue, [], .boolean => some ⟨.nil, (Primitive.denote.{0} .booleanTrue).down⟩
  | .booleanFalse, [], .boolean => some ⟨.nil, (Primitive.denote.{0} .booleanFalse).down⟩
  | .booleanAnd, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanAnd).down⟩
  | .booleanNot, [], .boolean =>
    some ⟨.ofList [.boolean], (Primitive.denote.{0} .booleanNot).down⟩
  | .booleanOr, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanOr).down⟩
  | .booleanImplies, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanImplies).down⟩
  | .booleanExclusiveOr, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanExclusiveOr).down⟩
  | .booleanEquivalent, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanEquivalent).down⟩
  | .booleanDifference, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanDifference).down⟩
  | .rationalLessThan, [], .boolean =>
    some ⟨.ofList [.rational, .rational], fun a b ↦
      @decide ((Primitive.denote.{0} .rationalLessThan).down a b) (Rat.instDecidableLt a b)⟩
  | .rationalLessEqual, [], .boolean =>
    some ⟨.ofList [.rational, .rational], fun a b ↦
      @decide ((Primitive.denote.{0} .rationalLessEqual).down a b) (Rat.instDecidableLe a b)⟩
  | .rationalEquals, [], .boolean =>
    some ⟨.ofList [.rational, .rational], fun a b ↦
      @decide ((Primitive.denote.{0} .rationalEquals).down a b) (instDecidableEqRat a b)⟩
  | .booleanCond, [], type =>
    some ⟨.ofList [.boolean, type, type], Primitive.denote.{0} .booleanCond _⟩
  | .naturalLessEqual, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalLessEqual).down a b) (Nat.decLe a b)⟩
  | .naturalEquals, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalEquals).down a b) (instDecidableEqNat a b)⟩
  | .naturalNotEquals, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalNotEquals).down a b)
        (instDecidableNot (dp := instDecidableEqNat a b))⟩
  | .naturalLessThan, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalLessThan).down a b) (Nat.decLt a b)⟩
  | .naturalAdd, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalAdd).down⟩
  | .naturalSub, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalSub).down⟩
  | .naturalMul, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMul).down⟩
  | .naturalMin, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMin).down⟩
  | .naturalMax, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMax).down⟩
  | .naturalDiv, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalDiv).down⟩
  | .naturalMod, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMod).down⟩
  | .stringCharacters, [], .array .character =>
    some ⟨.ofList [.string], (Primitive.denote.{0} .stringCharacters).down⟩
  | .stringOfCharacters, [], .string =>
    some ⟨.ofList [.array .character], (Primitive.denote.{0} .stringOfCharacters).down⟩
  | .characterToUpper, [], .character =>
    some ⟨.ofList [.character], (Primitive.denote.{0} .characterToUpper).down⟩
  | .characterEquals, [], .boolean =>
    some ⟨.ofList [.character, .character], (Primitive.denote.{0} .characterEquals).down⟩
  | .characterNotEquals, [], .boolean =>
    some ⟨.ofList [.character, .character], (Primitive.denote.{0} .characterNotEquals).down⟩
  | .arrayLength, [item], .natural =>
    some ⟨.ofList [.array item], Primitive.denote.{0} .arrayLength _⟩
  | .arrayEvery, [item], .boolean =>
    some ⟨.ofList [.array item, .unary item .boolean], Primitive.denote.{0} .arrayEvery _⟩
  | .arrayContains, [item], .boolean => do
    let equality ← item.equality? interpretation.types
    return ⟨.ofList [.array item, item],
      letI := equality; Primitive.denote.{0} .arrayContains (item.Denotation interpretation.types)⟩
  | .arrayHead, [], .option item =>
    some ⟨.ofList [.array item], Primitive.denote.{0} .arrayHead _⟩
  | .arrayLast, [], .option item =>
    some ⟨.ofList [.array item], Primitive.denote.{0} .arrayLast _⟩
  | .arrayTakeWhile, [], .array item =>
    some ⟨.ofList [.unary item .boolean, .array item], Primitive.denote.{0} .arrayTakeWhile _⟩
  | .arrayMap, [domain], .array codomain =>
    some ⟨.ofList [.unary domain codomain, .array domain], Primitive.denote.{0} .arrayMap _ _⟩
  | .arrayFoldl, [item], accumulator =>
    some ⟨.ofList [.binary accumulator item accumulator, accumulator, .array item],
      Primitive.denote.{0} .arrayFoldl _ _⟩
  | .stringPush, [], .string =>
    some ⟨.ofList [.string, .character], (Primitive.denote.{0} .stringPush).down⟩
  | .streamMap, [domain], .stream codomain =>
    some ⟨.ofList [.unary domain codomain, .stream domain], Primitive.denote.{0} .streamMap _ _⟩
  | .sequenceMap, [domain], .sequence codomain =>
    some ⟨.ofList [.unary domain codomain, .sequence domain],
      Primitive.denote.{0} .sequenceMap _ _⟩
  | .streamCons, [], .stream item =>
    some ⟨.ofList [item, .stream item], Primitive.denote.{0} .streamCons _⟩
  | .streamTail, [], .stream item =>
    some ⟨.ofList [.stream item], Primitive.denote.{0} .streamTail _⟩
  | .streamConst, [], .stream item =>
    some ⟨.ofList [item], Primitive.denote.{0} .streamConst _⟩
  | .sequenceNil, [], .sequence item =>
    some ⟨.nil, Primitive.denote.{0} .sequenceNil (item.Denotation interpretation.types)⟩
  | .sequenceCons, [], .sequence item =>
    some ⟨.ofList [item, .sequence item], Primitive.denote.{0} .sequenceCons _⟩
  | .resumptionOutputs, [res], .sequence output =>
    some ⟨.ofList [.resumption output res], Primitive.denote.{0} .resumptionOutputs _ _⟩
  | .monadicResumptionOutputs, [res], .monadicStream output =>
    some ⟨.ofList [.monadicResumption output res],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicResumptionOutputs interpretation.types.monad _ _⟩
  | .streamMapAccum, [stateType, input], .stream output =>
    some ⟨.ofList [.binary stateType input (.product none output stateType), stateType,
      .stream input], Primitive.denote.{0} .streamMapAccum _ _ _⟩
  | .streamScan, [input], .stream stateType =>
    some ⟨.ofList [.binary stateType input stateType, stateType, .stream input],
      Primitive.denote.{0} .streamScan _ _⟩
  | .streamUnfold, [stateType], .stream output =>
    some ⟨.ofList [.unary stateType (.product none output stateType), stateType],
      Primitive.denote.{0} .streamUnfold _ _⟩
  | .sequenceUnfold, [stateType], .sequence output =>
    some ⟨.ofList [.unary stateType (.option (.product none output stateType)), stateType],
      Primitive.denote.{0} .sequenceUnfold _ _⟩
  | .resumptionUnfold, [stateType], .resumption output result =>
    some ⟨.ofList [.unary stateType (.sum result (.product none output stateType)), stateType],
      Primitive.denote.{0} .resumptionUnfold _ _ _⟩
  | .monadPure, [], .monadic item =>
    some ⟨.ofList [item],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadPure interpretation.types.monad _⟩
  | .monadMap, [domain], .monadic codomain =>
    some ⟨.ofList [.unary domain codomain, .monadic domain],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadMap interpretation.types.monad _ _⟩
  | .monadBind, [domain], .monadic codomain =>
    some ⟨.ofList [.monadic domain, .unary domain (.monadic codomain)],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadBind interpretation.types.monad _ _⟩
  | .monadMap₂, [a, b], .monadic codomain =>
    some ⟨.ofList [.binary a b codomain, .monadic a, .monadic b],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadMap₂ interpretation.types.monad _ _ _⟩
  | .monadicStreamUnfold, [stateType], .monadicStream output =>
    some ⟨.ofList [.unary stateType (.monadic (.product none output stateType)), stateType],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamUnfold interpretation.types.monad _ _⟩
  | .monadicStreamUnfoldOption, [stateType], .monadicStream output =>
    some ⟨.ofList [.unary stateType (.monadic (.option (.product none output stateType))),
      stateType], letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamUnfoldOption interpretation.types.monad _ _⟩
  | .monadicStreamMapAccum, [stateType, input], .monadicStream output =>
    some ⟨.ofList [.binary stateType input (.monadic (.product none output stateType)), stateType,
      .stream input], letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamMapAccum interpretation.types.monad _ _ _⟩
  | .monadicStreamScan, [input], .monadicStream stateType =>
    some ⟨.ofList [.binary stateType input (.monadic stateType), stateType, .stream input],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamScan interpretation.types.monad _ _⟩
  | .monadicStreamMap, [domain], .monadicStream codomain =>
    some ⟨.ofList [.unary domain codomain, .monadicStream domain],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamMap interpretation.types.monad _ _⟩
  | .monadicResumptionUnfold, [stateType], .monadicResumption output result =>
    some ⟨.ofList [.unary stateType (.monadic (.sum result (.product none output stateType))),
      stateType], letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicResumptionUnfold interpretation.types.monad _ _ _⟩
  | .computationFail, [error], .monadic item =>
    interpretation.exceptions.findSome? fun ⟨found, instance_⟩ ↦
      if same : found = error then
        letI : MonadExcept (error.Denotation interpretation.types) interpretation.types.monad :=
          same ▸ instance_
        some ⟨.ofList [error],
          Primitive.denote.{0} .computationFail _ interpretation.types.monad
            (item.Denotation interpretation.types)⟩
      else none
  | .streamZip, [], .stream (.product none a b) =>
    some ⟨.ofList [.stream a, .stream b], Primitive.denote.{0} .streamZip _ _ _ Prod.mk⟩
  | .arrayGet, [], item =>
    some ⟨.ofList [.array item, .natural, item], fun xs ↦
      Primitive.denote.{0} .arrayGet _ xs.toArray⟩
  | .arrayGetOption, [], .option item =>
    some ⟨.ofList [.array item, .natural], fun xs ↦
      Primitive.denote.{0} .arrayGetOption _ xs.toArray⟩
  | .arraySize, [item], .natural =>
    some ⟨.ofList [.array item], fun xs ↦ Primitive.denote.{0} .arraySize _ xs.toArray⟩
  | op, inferred, expected => op.numericAt? interpretation.types inferred expected

end Translator.Core
