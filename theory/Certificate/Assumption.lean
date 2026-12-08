/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Template

import Mathlib.Data.List.TakeWhile
import all Binding.Effect.Rules
import all Init.Data.FloatArray.Basic
import all TypeScript.Template

/-!
# Assumption

The module proves the assumption of every rule of Effect in
{name}`Translator.Effect.provedPrimitives` from the JavaScript model alone, and derives
{name}`Translator.Core.Primitive.rationalQuotient` from its component assumptions.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- A rule at a fixed signature needs its computation proof only at that signature. All other
requested result types and all nonempty lists of type arguments are refused. -/
private theorem assumption_fixed {primitive : Primitive} {result : SemanticType}
    {domains : SemanticTypes}
    {operation : domains.Denotation interpretation.types (result.Denotation interpretation.types)}
    (signature : primitive.fixedSignature? interpretation.types =
      some ⟨result, domains, operation⟩ := by rfl)
    (fixed : ∀ inferred type, primitive.signature? interpretation inferred type =
      primitive.fixedAt? interpretation.types inferred type := by intro xs t; cases xs <;> rfl)
    (ordinary : primitive ≠ .rationalLiteral := by decide)
    (computes : ∀ env, ComputesOp host representation primitive env domains result operation []) :
    Assumption host representation primitive := by
  simp only [Assumption, ordinary, ↓reduceIte]
  intro inferred type _ _ h env
  rw [fixed] at h
  cases inferred with
  | cons => contradiction
  | nil =>
    simp only [Primitive.fixedAt?, signature, bind, Option.bind] at h
    split at h
    · rename_i same
      subst type
      cases h
      exact computes env
    · contradiction

/-- An eight-bit residue never sets the sign bit of a 32-bit word. -/
private theorem signedWord_byte (x : UInt8) : Value.signedWord x.toNat = .number x.toNat := by
  have small := x.toNat_lt
  simp only [Value.signedWord, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega)]
  split <;> first | rfl | omega

/-- The unsigned right shift by zero projects an integer to its low 32 bits. -/
private theorem unsigned_of_word {environment : Environment} {expression : TypeScript.Expression}
    {v : Value} {bits : Nat} (ev : Evaluates host environment expression v)
    (word : v.word32? = some bits) :
    Evaluates host environment (.binary .unsignedShiftRight expression (.literal (.number 0)))
      (.number bits) :=
  .bitwise ev .literal (by
    simp only [bitwise?, word, Value.ofLiteral]
    change some (Value.number (bits >>> 0)) = _
    simp)

/-- Masking an integer with a 32-bit residue by 255 gives its low eight bits. -/
private theorem byte_of_word {environment : Environment} {expression : TypeScript.Expression}
    {v : Value} {bits : Nat} (ev : Evaluates host environment expression v)
    (word : v.word32? = some bits) :
    Evaluates host environment (.binary .bitwiseAnd expression (.literal (.number 255)))
      (.number (bits % 256)) := by
  apply Evaluates.bitwise ev .literal
  simp only [bitwise?, word, Value.ofLiteral]
  change some (Value.signedWord (bits &&& (255 % 2 ^ 32))) = _
  rw [show 255 % 2 ^ 32 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact congrArg some (signedWord_byte bits.toUInt8)

/-- The low 32-bit residue of the signed difference of two 32-bit words. -/
private theorem word32?_ofInt_sub {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (Value.ofInt ((a : Int) - b)).word32? = some ((2 ^ 32 + a - b) % 2 ^ 32) := by
  cases h : (a : Int) - b with
  | ofNat n =>
    change (a : Int) - b = (n : Int) at h
    have le : b ≤ a := by omega
    have hn : n = a - b := by omega
    subst hn
    simp only [Value.ofInt, Value.word32?, Option.some.injEq]
    omega
  | negSucc n =>
    change (a : Int) - b = -((n + 1 : Nat) : Int) at h
    have lt : a < b := by omega
    have hn : n + 1 = b - a := by omega
    simp only [Value.ofInt, Value.word32?, Option.some.injEq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Bitwise operators return a signed word, from which masking or shifting recovers the unsigned
value. -/
private theorem evaluates_bitwise {environment : Environment} {left right : TypeScript.Expression}
    {a b : Value} {operator : TypeScript.BinaryOperator} {bits : Nat}
    (le : Evaluates host environment left a) (re : Evaluates host environment right b)
    (result : bitwise? operator a b = some (.signedWord bits)) :
    (∀ x : UInt8, bits = x.toNat →
      Evaluates host environment (.binary operator left right) (.number x.toNat)) ∧
    (∀ x : UInt32, bits = x.toNat → Evaluates host environment
      (.binary .unsignedShiftRight (.binary operator left right) (.literal (.number 0)))
      (.number x.toNat)) := by
  constructor <;> rintro x rfl
  · exact .bitwise le re (result.trans (congrArg some (signedWord_byte x)))
  · exact unsigned_of_word host (.bitwise le re result)
      ((Value.word32?_signedWord x.toNat).trans (congrArg some (Nat.mod_eq_of_lt x.toNat_lt)))

/-- Checking zero before taking the remainder matches total division modulo zero. -/
private theorem evaluates_mod {environment : Environment} {left right : TypeScript.Expression}
    {x y : Nat} (le : Evaluates host environment left (.number x))
    (re : Evaluates host environment right (.number y)) (xb : x < 2 ^ 53) (yb : y < 2 ^ 53) :
    Evaluates host environment
      (.conditional (.binary .strictEquals right (.literal (.number 0))) left
        (.binary .remainder left right))
      (.number (x % y)) := by
  by_cases zero : y = 0
  · simp only [zero, Nat.mod_zero]
    exact .conditionalTrue (.compare re .literal (by
      simp [Value.ofLiteral, compare?, strictlyEqual?, zero])) le
  · exact .conditionalFalse (.compare re .literal (by simp [Value.ofLiteral, compare?,
      strictlyEqual?, zero])) (.arithmetic le re (by simp [arithmetic?, zero]) xb yb
      (lt_of_le_of_lt (Nat.mod_le x y) xb))

/-- Masking an unsigned number by 7 computes its residue modulo 8. -/
private theorem nibble_of_word {environment : Environment} {expression : TypeScript.Expression}
    {x : UInt8} (ev : Evaluates host environment expression (.number x.toNat)) :
    Evaluates host environment (.binary .bitwiseAnd expression (.literal (.number 7)))
      (.number (x.toNat % 8)) := by
  refine .bitwise ev .literal ?_
  have h := x.toNat_lt
  change some (Value.signedWord ((x.toNat % 2 ^ 32) &&& 7)) = _
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 32 by omega),
    show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Value.signedWord, Nat.mod_eq_of_lt (show x.toNat % 8 < 2 ^ 32 by omega)]
  split <;> first | rfl | omega

/-- A sequence of uniquely represented elements is the pointwise image of the represented list. -/
private theorem eq_map_of_forall₂ {α : Type} (encode : α → Value) :
    ∀ {vs xs}, List.Forall₂ (fun v x ↦ v = encode x) vs xs → vs = xs.map encode
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons rfl rest => congrArg (_ :: ·) (eq_map_of_forall₂ encode rest)

/-- Exact natural subtraction matches its bounded conditional template. -/
private theorem computes_naturalSub (environment : Environment) :
    ComputesOp host representation .naturalSub environment (.ofList [.natural, .natural]) .natural
      (Primitive.denote.{0} .naturalSub).down [] := by
  rintro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
  cases writes_eq (primitive := .naturalSub) rfl w
  have bounded : x - y < 2 ^ 53 := lt_of_le_of_lt (Nat.sub_le x y) xb
  by_cases order : y ≤ x
  · exact ⟨_, .conditionalTrue (.compare re le (by simp [compare?, order]))
      (.arithmetic le re (by simp [arithmetic?, order]) xb yb bounded), rfl, bounded⟩
  · exact ⟨_, .conditionalFalse (.compare re le (by simp [compare?, order])) .literal,
      by simp [Value.ofLiteral, Primitive.denote, Nat.sub_eq_zero_of_le (Nat.le_of_not_le order)],
      bounded⟩

/-- Converts a character literal via {lit}`toUpperCase` on ASCII lowercase letters. -/
private theorem computes_characterToUpper (environment : Environment) :
    ComputesOp host representation .characterToUpper environment (.ofList [.character]) .character
      (Primitive.denote.{0} .characterToUpper).down [] := by
  rintro _ (c : Char) ⟨_, evaluated, rfl⟩ _ w
  cases writes_eq (primitive := .characterToUpper) rfl w
  obtain ⟨atLeast, atMost⟩ := compare?_letter c
  have unchanged : ¬(97 ≤ c.toNat ∧ c.toNat ≤ 122) →
      JavaScript.Value.string (String.singleton c) = .string (String.singleton c.toUpper) :=
    fun outside ↦ congrArg (JavaScript.Value.string ∘ String.singleton) (by
      unfold Char.toUpper
      exact (dite_eq_right_iff.mpr fun inside ↦
        absurd ⟨UInt32.le_iff_toNat_le.mp inside.1, UInt32.le_iff_toNat_le.mp inside.2⟩
          outside).symm)
  by_cases lower : 97 ≤ c.toNat
  · by_cases upper : c.toNat ≤ 122
    · refine ⟨_, .conditionalTrue (.andTrue (.compare .literal evaluated
        (atLeast.trans (by simp [lower]))) (.compare evaluated .literal
          ((atMost lower).trans (by simp [upper]))))
        (.method evaluated rfl .nil (.intrinsic (.stringToUpperCase (by simp; omega)))), ?_⟩
      change _ = JavaScript.Value.string (String.singleton c.toUpper)
      congr 1; apply String.ext; simp [String.toList_map]
    · exact ⟨_, .conditionalFalse (.andTrue (.compare .literal evaluated
        (atLeast.trans (by simp [lower]))) (.compare evaluated .literal
          ((atMost lower).trans (by simp [upper])))) evaluated, unchanged (by omega)⟩
  · exact ⟨_, .conditionalFalse (.andFalse (.compare .literal evaluated
      (atLeast.trans (by simp [lower])))) evaluated, unchanged (by omega)⟩

/-- Taking a prefix matching a predicate matches its guarded {lit}`slice` / {lit}`findIndex`
template. -/
private theorem assumption_arrayTakeWhile :
    Assumption host representation .arrayTakeWhile := by
  intro i t _ _ h env; rcases i with _ | _ <;> cases t <;> cases h
  rename_i item
  rintro _ p ⟨predVal, predicate, predicateRepresents⟩ _ xs ⟨_, listed, values, rfl, bound, all⟩ _
    ⟨_, _, ⟨⟩, ⟨⟩⟩
  have called := calls_predicate host representation predicateRepresents
  let innerEnv : Environment := [("predicate", predVal), ("values", .array values)] ++ env
  have valsEval : Evaluates host innerEnv (.identifier "values") (.array values) := .identifier rfl
  have every : Evaluates host innerEnv
      (.call (.member (.identifier "values") "every") [.identifier "predicate"])
      (.boolean ((xs : List _).all p)) :=
    .method valsEval rfl (.cons (.identifier rfl) .nil)
      (.intrinsic (.arrayEvery (every_of_forall₂ host representation (index := 0) called all)))
  have wrap : ∀ {tp t1 t2 body result}, Evaluates host innerEnv body result →
      Evaluates host env (.call (.arrow tp [.mk (.identifier "values") t1,
        .mk (.identifier "predicate") t2] .inline none (.expression body)) [_, _]) result :=
    fun evalBody ↦ .call (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h) .arrow
      (.cons listed (.cons predicate .nil))
      (.closure (bound := [("predicate", predVal), ("values", .array values)])
        (by simp [bindParameters?, bind?]) (.expression evalBody))
  cases holds : (xs : List _).all p
  · have negated : ∀ argument x, Represents host representation item argument x → ∀ extra,
        Calls host (.closure innerEnv [.mk (.identifier "value") none]
          (.expression (.not (.call (.identifier "predicate") [.identifier "value"]))))
          .undefined (argument :: extra) (.boolean (!p x)) :=
      fun argument x represents _ ↦
        .closure (bound := [("value", argument)]) (by simp [bindParameters?, bind?])
          (.expression (.not (.call (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
            (.identifier rfl) (.cons (.identifier rfl) .nil) (called argument x represents []))))
    obtain ⟨found, foundIdx, prefixRepresents⟩ :=
      findsIndex_of_forall₂ host representation (index := 0) (whole := .array values)
        negated all holds
    refine ⟨_, wrap (.conditionalFalse (holds ▸ every) (.method valsEval rfl
      (.cons .literal (.cons (.method valsEval rfl (.cons .arrow .nil)
        (.intrinsic (.arrayFindIndex (by simpa using foundIdx)))) .nil))
      (.intrinsic (.arraySlice bound)))),
      _, rfl, by simpa using (List.length_take_le' found values).trans_lt bound,
      by simpa [Primitive.denote] using prefixRepresents⟩
  · exact ⟨_, wrap (.conditionalTrue (holds ▸ every) valsEval), values, rfl, bound,
      by simpa [Primitive.denote, List.takeWhile_eq_self_iff.mpr (List.all_eq_true.mp holds)]
        using all⟩

/-- Word operations on unsigned bytes and 32-bit words satisfy their rules. -/
private theorem computes_word {primitive : Primitive}
    (member : primitive ∈ [.uint8And, .uint8Or, .uint8Xor, .uint32And, .uint32Or, .uint32Xor,
      .uint8OfNatural, .uint32ToUInt8, .uint32OfNatural, .uint8Add, .uint8Sub, .uint8Mul,
      .uint8ShiftLeft, .uint32Add, .uint32Sub, .uint32Mul, .uint32ShiftRight, .uint8Mod,
      .uint32Mod, .uint32Complement, .uint32ShiftLeft, .uint8Complement, .uint8ShiftRight]) :
    Assumption host representation primitive := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply assumption_fixed host representation
    intro environment
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8And) rfl w
    refine ⟨_, (evaluates_bitwise host le re ?_).1 (x &&& y) rfl, rfl⟩
    simp [bitwise?, Value.word32?, UInt8.toNat_and]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Or) rfl w
    refine ⟨_, (evaluates_bitwise host le re ?_).1 (x ||| y) rfl, rfl⟩
    simp [bitwise?, Value.word32?, UInt8.toNat_or]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Xor) rfl w
    refine ⟨_, (evaluates_bitwise host le re ?_).1 (x ^^^ y) rfl, rfl⟩
    simp [bitwise?, Value.word32?, UInt8.toNat_xor]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32And) rfl w
    refine ⟨_, (evaluates_bitwise host le re ?_).2 (x &&& y) rfl, rfl⟩
    simp [bitwise?, Value.word32?, UInt32.toNat_and,
      Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Or) rfl w
    refine ⟨_, (evaluates_bitwise host le re ?_).2 (x ||| y) rfl, rfl⟩
    simp [bitwise?, Value.word32?, UInt32.toNat_or,
      Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Xor) rfl w
    refine ⟨_, (evaluates_bitwise host le re ?_).2 (x ^^^ y) rfl, rfl⟩
    simp [bitwise?, Value.word32?, UInt32.toNat_xor,
      Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt]
  · rintro _ (n : Nat) ⟨_, e, rfl, _⟩ _ w
    cases writes_eq (primitive := .uint8OfNatural) rfl w
    exact ⟨_, byte_of_word host e rfl, congrArg Value.number (Nat.mod_mod_of_dvd n (by decide))⟩
  · rintro _ (x : UInt32) ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ToUInt8) rfl w
    exact ⟨_, byte_of_word host e (congrArg some (Nat.mod_eq_of_lt x.toNat_lt)), rfl⟩
  · rintro _ (n : Nat) ⟨_, e, rfl, _⟩ _ w
    cases writes_eq (primitive := .uint32OfNatural) rfl w
    exact ⟨_, unsigned_of_word host e rfl, rfl⟩
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Add) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have arithmetic := Evaluates.arithmetic (operator := .add) le re rfl
      (by omega) (by omega) (by omega)
    refine ⟨_, byte_of_word host arithmetic rfl, ?_⟩
    change Value.number ((x.toNat + y.toNat) % 2 ^ 32 % 256) = .number (x + y).toNat
    rw [UInt8.toNat_add, Nat.mod_mod_of_dvd _ (by decide)]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Sub) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have sub := Evaluates.integerSubtract (x := x.toNat) (y := y.toNat) le re
      (by omega) (by omega) (by omega)
    have residue := word32?_ofInt_sub (show x.toNat < 2 ^ 32 by omega)
      (show y.toNat < 2 ^ 32 by omega)
    refine ⟨_, byte_of_word host sub residue, ?_⟩
    change Value.number ((2 ^ 32 + x.toNat - y.toNat) % 2 ^ 32 % 256) = .number (x - y).toNat
    rw [UInt8.toNat_sub, Nat.mod_mod_of_dvd _ (by decide),
      show 2 ^ 32 + x.toNat - y.toNat = (2 ^ 8 - y.toNat + x.toNat) + 256 * (2 ^ 24 - 1) by omega,
      Nat.add_mul_mod_self_left, show (2 ^ 8 : Nat) = 256 by decide]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Mul) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have prodLt : x.toNat * y.toNat < 2 ^ 16 := by
      simpa using Nat.mul_lt_mul_of_lt_of_lt xl yl
    have arithmetic := Evaluates.arithmetic (operator := .multiply) le re rfl
      (by omega) (by omega) (by omega)
    refine ⟨_, byte_of_word host arithmetic rfl, ?_⟩
    change Value.number ((x.toNat * y.toNat) % 2 ^ 32 % 256) = .number (x * y).toNat
    rw [UInt8.toNat_mul, Nat.mod_mod_of_dvd _ (by decide)]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8ShiftLeft) rfl w
    have small : y.toNat % 8 % 32 = y.toNat % 8 := Nat.mod_eq_of_lt (by omega)
    have shift := Evaluates.bitwise (operator := .shiftLeft)
      (z := .signedWord (x.toNat <<< (y.toNat % 8))) le (nibble_of_word host re)
      (by simp [bitwise?, Value.word32?, small])
    refine ⟨_, byte_of_word host shift (Value.word32?_signedWord _), ?_⟩
    change Value.number ((x.toNat <<< (y.toNat % 8)) % 2 ^ 32 % 256) = .number (x <<< y).toNat
    rw [UInt8.toNat_shiftLeft, Nat.mod_mod_of_dvd _ (by decide)]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Add) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have arithmetic := Evaluates.arithmetic (operator := .add) le re rfl
      (by omega) (by omega) (by omega)
    refine ⟨_, unsigned_of_word host arithmetic rfl, ?_⟩
    change Value.number _ = .number (x + y).toNat
    simp [UInt32.toNat_add]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Sub) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have sub := Evaluates.integerSubtract (x := x.toNat) (y := y.toNat) le re
      (by omega) (by omega) (by omega)
    refine ⟨_, unsigned_of_word host sub (word32?_ofInt_sub xl yl), ?_⟩
    change Value.number _ = .number (x - y).toNat
    rw [UInt32.toNat_sub, show 2 ^ 32 - y.toNat + x.toNat = 2 ^ 32 + x.toNat - y.toNat by omega]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Mul) rfl w
    have mul := Evaluates.method (name := "imul") (object := .symbol (.global "Math")) .symbol rfl
      (.cons le (.cons re .nil)) (.intrinsic (.mathImul (host := host)))
    exact ⟨_, unsigned_of_word host mul
      ((Value.word32?_signedWord (x * y).toNat).trans
        (congrArg some (Nat.mod_eq_of_lt (x * y).toNat_lt))), rfl⟩
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ShiftRight) rfl w
    refine ⟨_, .bitwise le re ?_, rfl⟩
    change bitwise? _ _ _ = some (.number ((x >>> y).toNat))
    simp [bitwise?, Value.word32?, UInt32.toNat_shiftRight,
      Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Mod) rfl w
    have xb := x.toNat_lt; have yb := y.toNat_lt
    exact ⟨_, evaluates_mod host le re (by omega) (by omega),
      congrArg Value.number (UInt8.toNat_mod x y).symm⟩
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Mod) rfl w
    have xb := x.toNat_lt; have yb := y.toNat_lt
    exact ⟨_, evaluates_mod host le re (by omega) (by omega),
      congrArg Value.number (UInt32.toNat_mod x y).symm⟩
  · rintro _ (x : UInt32) ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Complement) rfl w
    have word : (Value.number x.toNat).word32? = some x.toNat :=
      congrArg some (Nat.mod_eq_of_lt x.toNat_lt)
    have complement := Evaluates.complement e word
    have residue := Value.word32?_signedWord (~~~x).toNat
    rw [Nat.mod_eq_of_lt (~~~x).toNat_lt, UInt32.toNat_not] at residue
    exact ⟨_, unsigned_of_word host complement residue,
      congrArg Value.number (UInt32.toNat_not x).symm⟩
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ShiftLeft) rfl w
    have shift := Evaluates.bitwise (operator := .shiftLeft)
      (z := Value.signedWord (x.toNat <<< (y.toNat % 32))) le re (by
      simp [bitwise?, Value.word32?, Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt])
    exact ⟨_, unsigned_of_word host shift (Value.word32?_signedWord _),
      by change Value.number _ = .number (x <<< y).toNat; rw [UInt32.toNat_shiftLeft]⟩
  · rintro _ (x : UInt8) ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Complement) rfl w
    refine ⟨_, .bitwise e .literal ?_, rfl⟩
    change bitwise? _ _ _ = some (.number (~~~x).toNat)
    have low : (x ^^^ (-1 : UInt8)).toNat = x.toNat ^^^ 255 := UInt8.toNat_xor x (-1)
    have full := signedWord_byte (x ^^^ (-1 : UInt8))
    rw [low] at full
    simp only [UInt8.xor_neg_one] at low
    simp [bitwise?, Value.word32?, Value.ofLiteral, low, full]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8ShiftRight) rfl w
    refine ⟨_, .bitwise le (nibble_of_word host re) ?_, rfl⟩
    change bitwise? _ _ _ = some (.number (x >>> y).toNat)
    have small : y.toNat % 8 % 32 = y.toNat % 8 := Nat.mod_eq_of_lt (by omega)
    simp [bitwise?, Value.word32?, UInt8.toNat_shiftRight, small]

/-- Signed integers, binary64 arithmetic and typed buffers satisfy their rules. -/
private theorem assumption_of_scalarAndBuffer {primitive : Primitive}
    (member : primitive ∈ [.floatAdd, .floatSub, .floatMul, .floatDiv, .floatNegate, .floatMin,
      .floatMax, .floatFloor, .floatCeil, .floatSqrt, .floatAbsolute, .uint8ToNatural,
      .uint32ToNatural, .uint8ToUInt32, .integerOfNatural, .byteArraySize, .floatArraySize,
      .byteArrayEmpty, .byteArrayOfArray, .floatArrayEmpty, .floatArrayOfArray, .integerNegate,
      .integerAbsolute, .integerToNatural, .integerMin, .integerMax, .byteArrayGet,
      .floatArrayGet]) :
    Assumption host representation primitive := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply assumption_fixed host representation
    intro environment
  all_goals try
    rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w
    cases writes_eq (writes := w) rfl
    exact ⟨_, .floatArithmetic le re rfl, rfl⟩
  · rintro _ _ ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .floatNegate) rfl w
    exact ⟨_, .floatNegate e, rfl⟩
  · rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w; cases writes_eq (primitive := .floatMin) rfl w
    exact ⟨_, .method .symbol rfl (.cons le (.cons re .nil)) (.intrinsic .floatMin), rfl⟩
  · rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w; cases writes_eq (primitive := .floatMax) rfl w
    exact ⟨_, .method .symbol rfl (.cons le (.cons re .nil)) (.intrinsic .floatMax), rfl⟩
  · rintro _ _ ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .floatFloor) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathFloor), rfl⟩
  · rintro _ _ ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .floatCeil) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathCeil), rfl⟩
  · rintro _ _ ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .floatSqrt) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathSqrt), rfl⟩
  · rintro _ _ ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .floatAbsolute) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathAbs), rfl⟩
  · rintro _ (x : UInt8) ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .uint8ToNatural) rfl w
    exact ⟨_, e, rfl, lt_trans (UInt8.toNat_lt x) (by decide)⟩
  · rintro _ (x : UInt32) ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .uint32ToNatural) rfl w
    exact ⟨_, e, rfl, lt_trans (UInt32.toNat_lt x) (by decide)⟩
  · rintro _ _ ⟨_, e, rfl⟩ _ w; cases writes_eq (primitive := .uint8ToUInt32) rfl w
    exact ⟨_, e, rfl⟩
  · rintro _ _ ⟨_, e, rfl, bound⟩ _ w; cases writes_eq (primitive := .integerOfNatural) rfl w
    exact ⟨_, e, rfl, bound⟩
  · rintro _ _ ⟨_, e, rfl, bound⟩ _ w; cases writes_eq (primitive := .byteArraySize) rfl w
    exact ⟨_, .member e rfl, rfl, lt_trans bound (by decide)⟩
  · rintro _ _ ⟨_, e, rfl, bound⟩ _ w; cases writes_eq (primitive := .floatArraySize) rfl w
    exact ⟨_, .member e rfl, rfl, lt_trans bound (by decide)⟩
  · rintro _ w; cases writes_eq (primitive := .byteArrayEmpty) rfl w
    exact ⟨_, .method .symbol rfl .nil (.intrinsic .uint8ArrayOf), rfl,
      by change 0 < 2 ^ 32; decide⟩
  · rintro _ (xs : List UInt8) ⟨_, e, vs, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .byteArrayOfArray) rfl w
    obtain rfl := eq_map_of_forall₂ (fun x : UInt8 ↦ Value.number x.toNat) all
    have len : xs.length < 2 ^ 32 := by simpa using bound
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic (.uint8ArrayFrom len)),
      rfl, by change xs.toArray.size < 2 ^ 32; simpa using len⟩
  · rintro _ w; cases writes_eq (primitive := .floatArrayEmpty) rfl w
    exact ⟨_, .method .symbol rfl .nil (.intrinsic .float64ArrayOf), rfl,
      by change 0 < 2 ^ 32; decide⟩
  · rintro _ (xs : List Float) ⟨_, e, vs, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .floatArrayOfArray) rfl w
    obtain rfl := eq_map_of_forall₂ Value.binary64 all
    have len : xs.length < 2 ^ 32 := by simpa using bound
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic (.float64ArrayFrom len)),
      rfl, by change xs.toArray.size < 2 ^ 32; simpa using len⟩
  · rintro _ (x : Int) ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .integerNegate) rfl w
    have negated : (0 - x).natAbs < 2 ^ 53 := by simpa using bound
    refine ⟨_, .integerSubtract (x := 0) .literal e (by decide) bound negated, ?_, ?_⟩
    · change Value.ofInt (0 - x) = .ofInt (-x); rw [zero_sub]
    · change (-x).natAbs < 2 ^ 53; simpa using bound
  · rintro _ (x : Int) ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .integerAbsolute) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic (.integerAbs bound)), rfl, bound⟩
  · rintro _ (x : Int) ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .integerToNatural) rfl w
    cases x with
    | ofNat n =>
      by_cases zero : n = 0
      · subst n; exact ⟨_, .conditionalFalse (.compare .literal e rfl) .literal, rfl,
          by change 0 < 2 ^ 53; decide⟩
      · exact ⟨_, .conditionalTrue (.compare .literal e
          (by simp [Value.ofInt, Value.ofLiteral, compare?, Nat.pos_of_ne_zero zero])) e,
          rfl, bound⟩
    | negSucc n => exact ⟨_, .conditionalFalse (.compare .literal e rfl) .literal, rfl,
        by change 0 < 2 ^ 53; decide⟩
  · rintro _ (x : Int) ⟨_, le, rfl, xb⟩ _ (y : Int) ⟨_, re, rfl, yb⟩ _ w
    cases writes_eq (primitive := .integerMin) rfl w
    refine ⟨_, .method .symbol rfl (.cons le (.cons re .nil))
      (.intrinsic (.integerMin xb yb)), rfl, ?_⟩
    change (min x y).natAbs < 2 ^ 53
    rcases le_total x y with h | h <;> simp only [min_eq_left, min_eq_right, h] <;> assumption
  · rintro _ (x : Int) ⟨_, le, rfl, xb⟩ _ (y : Int) ⟨_, re, rfl, yb⟩ _ w
    cases writes_eq (primitive := .integerMax) rfl w
    refine ⟨_, .method .symbol rfl (.cons le (.cons re .nil))
      (.intrinsic (.integerMax xb yb)), rfl, ?_⟩
    change (max x y).natAbs < 2 ^ 53
    rcases le_total x y with h | h <;> simp only [max_eq_left, max_eq_right, h] <;> assumption
  · rintro _ (buffer : ByteArray) ⟨_, ea, rfl, _⟩ _ (i : Nat) ⟨_, ei, rfl, _⟩ _ w
    cases writes_eq (primitive := .byteArrayGet) rfl w
    obtain ⟨xs⟩ := buffer
    change ∃ v, _ ∧ v = Value.number (xs[i]!.toNat)
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    cases h : xs[i]? with
    | none => exact ⟨_, .coalesceUndefined (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) .literal, rfl⟩
    | some x => exact ⟨_, .coalesceNumber (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) rfl, rfl⟩
  · rintro _ (buffer : FloatArray) ⟨_, ea, rfl, _⟩ _ (i : Nat) ⟨_, ei, rfl, _⟩ _ w
    cases writes_eq (primitive := .floatArrayGet) rfl w
    obtain ⟨xs⟩ := buffer
    change ∃ v, _ ∧ v = Value.binary64 (xs[i]!)
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    cases h : xs[i]? with
    | none => exact ⟨_, .coalesceUndefined (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) .floatZero, rfl⟩
    | some x => exact ⟨_, .coalesceNumber (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) rfl, rfl⟩

/-- Every comparison on integers, machine words and binary64 numbers matches its operator. -/
private theorem assumption_of_comparison {primitive : Primitive}
    (member : primitive ∈ [.integerEquals, .integerNotEquals, .integerLessThan, .integerLessEqual,
      .uint8Equals, .uint8NotEquals, .uint8LessThan, .uint8LessEqual, .uint32Equals,
      .uint32NotEquals, .uint32LessThan, .uint32LessEqual, .floatEquals, .floatNotEquals,
      .floatLessThan, .floatLessEqual, .naturalEquals, .naturalNotEquals, .naturalLessThan,
      .naturalLessEqual, .characterEquals, .characterNotEquals]) :
    Assumption host representation primitive := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine assumption_compare host representation .integer .strictEquals
      (fun (a b : ℤ) ↦ decide (a = b)) ?_
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
    omega
  · refine assumption_compare host representation .integer .strictNotEquals
      (fun (a b : ℤ) ↦ decide (a ≠ b)) ?_
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
    omega
  · refine assumption_compare host representation .integer .lessThan
      (fun (a b : ℤ) ↦ decide (a < b)) ?_
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?] <;> omega
  · refine assumption_compare host representation .integer .lessEqual
      (fun (a b : ℤ) ↦ decide (a ≤ b)) ?_
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?] <;> omega
  · exact assumption_compare host representation .uint8 .strictEquals
      (fun (a b : UInt8) ↦ decide (a = b)) fun (a b : UInt8) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq, UInt8.toNat_inj]
  · exact assumption_compare host representation .uint8 .strictNotEquals
      (fun (a b : UInt8) ↦ decide (a ≠ b)) fun (a b : UInt8) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq, UInt8.toNat_inj]
  · exact assumption_compare host representation .uint8 .lessThan
      (fun (a b : UInt8) ↦ decide (a < b)) fun (a b : UInt8) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; simp [compare?, UInt8.lt_iff_toNat_lt]
  · exact assumption_compare host representation .uint8 .lessEqual
      (fun (a b : UInt8) ↦ decide (a ≤ b)) fun (a b : UInt8) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; simp [compare?, UInt8.le_iff_toNat_le]
  · exact assumption_compare host representation .uint32 .strictEquals
      (fun (a b : UInt32) ↦ decide (a = b)) fun (a b : UInt32) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq, UInt32.toNat_inj]
  · exact assumption_compare host representation .uint32 .strictNotEquals
      (fun (a b : UInt32) ↦ decide (a ≠ b)) fun (a b : UInt32) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq, UInt32.toNat_inj]
  · exact assumption_compare host representation .uint32 .lessThan
      (fun (a b : UInt32) ↦ decide (a < b)) fun (a b : UInt32) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; simp [compare?, UInt32.lt_iff_toNat_lt]
  · exact assumption_compare host representation .uint32 .lessEqual
      (fun (a b : UInt32) ↦ decide (a ≤ b)) fun (a b : UInt32) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; simp [compare?, UInt32.le_iff_toNat_le]
  · exact assumption_compare host representation .float .strictEquals
      (fun (a b : Float) ↦ a == b) fun (_ _ : Float) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; rfl
  · exact assumption_compare host representation .float .strictNotEquals
      (fun (a b : Float) ↦ a != b) fun (_ _ : Float) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; rfl
  · exact assumption_compare host representation .float .lessThan
      (fun (a b : Float) ↦ decide (a < b)) fun (_ _ : Float) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; rfl
  · exact assumption_compare host representation .float .lessEqual
      (fun (a b : Float) ↦ decide (a ≤ b)) fun (_ _ : Float) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; rfl
  · exact assumption_compare host representation .natural .strictEquals
      (fun (a b : ℕ) ↦ decide (a = b)) fun (_ _ : ℕ) _ _ lr rr ↦ by
        obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
  · exact assumption_compare host representation .natural .strictNotEquals
      (fun (a b : ℕ) ↦ decide (a ≠ b)) fun (_ _ : ℕ) _ _ lr rr ↦ by
        obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
  · exact assumption_compare host representation .natural .lessThan
      (fun (a b : ℕ) ↦ decide (a < b)) fun (_ _ : ℕ) _ _ lr rr ↦ by
        obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr; rfl
  · exact assumption_compare host representation .natural .lessEqual
      (fun (a b : ℕ) ↦ decide (a ≤ b)) fun (_ _ : ℕ) _ _ lr rr ↦ by
        obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr; rfl
  · exact assumption_compare host representation .character .strictEquals
      (fun (a b : Char) ↦ a == b) fun (_ _ : Char) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; simp [compare?, strictlyEqual?, String.singleton_inj]
  · exact assumption_compare host representation .character .strictNotEquals
      (fun (a b : Char) ↦ a != b) fun (_ _ : Char) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr
        simp [compare?, strictlyEqual?, bne, String.singleton_inj]

/-- The primitives discharged by the certificate. -/
def provedPrimitives : List Primitive := Effect.provedPrimitives

/-- Every primitive in {name}`provedPrimitives` satisfies its assumption in the JavaScript model. -/
theorem assumption_of_proved {primitive : Primitive} (h : primitive ∈ provedPrimitives) :
    Assumption host representation primitive := by
  by_cases word : primitive ∈ [.uint8And, .uint8Or, .uint8Xor, .uint32And, .uint32Or, .uint32Xor,
      .uint8OfNatural, .uint32ToUInt8, .uint32OfNatural, .uint8Add, .uint8Sub, .uint8Mul,
      .uint8ShiftLeft, .uint32Add, .uint32Sub, .uint32Mul, .uint32ShiftRight, .uint8Mod,
      .uint32Mod, .uint32Complement, .uint32ShiftLeft, .uint8Complement, .uint8ShiftRight]
  · exact computes_word host representation word
  by_cases scalar : primitive ∈ [.floatAdd, .floatSub, .floatMul, .floatDiv, .floatNegate,
      .floatMin, .floatMax, .floatFloor, .floatCeil, .floatSqrt, .floatAbsolute, .uint8ToNatural,
      .uint32ToNatural, .uint8ToUInt32, .integerOfNatural, .byteArraySize, .floatArraySize,
      .byteArrayEmpty, .byteArrayOfArray, .floatArrayEmpty, .floatArrayOfArray, .integerNegate,
      .integerAbsolute, .integerToNatural, .integerMin, .integerMax, .byteArrayGet,
      .floatArrayGet]
  · exact assumption_of_scalarAndBuffer host representation scalar
  by_cases comp : primitive ∈ [.integerEquals, .integerNotEquals, .integerLessThan,
      .integerLessEqual, .uint8Equals, .uint8NotEquals, .uint8LessThan, .uint8LessEqual,
      .uint32Equals, .uint32NotEquals, .uint32LessThan, .uint32LessEqual, .floatEquals,
      .floatNotEquals, .floatLessThan, .floatLessEqual, .naturalEquals, .naturalNotEquals,
      .naturalLessThan, .naturalLessEqual, .characterEquals, .characterNotEquals]
  · exact assumption_of_comparison host representation comp
  simp only [provedPrimitives, Effect.provedPrimitives, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals try contradiction
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ ⟨_, _, ⟨⟩, ⟨⟩⟩; exact ⟨_, .literal, rfl⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ ⟨_, _, ⟨⟩, ⟨⟩⟩; exact ⟨_, .literal, rfl⟩
  · exact assumption_bool2 host representation (· && ·) fun x _ le re _ w ↦ by
      cases writes_eq (primitive := .booleanAnd) rfl w
      cases x <;> first | exact .andFalse le | exact .andTrue le re
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ _ ⟨_, e, rfl⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩; exact ⟨_, .not e, rfl⟩
  · exact assumption_bool2 host representation (· || ·) fun x _ le re _ w ↦ by
      cases writes_eq (primitive := .booleanOr) rfl w
      cases x <;> first | exact .orFalse le re | exact .orTrue le
  · exact assumption_booleanCond host representation
  · exact assumption_bool2 host representation (· ⇨ ·) fun x y le re _ w ↦ by
      cases writes_eq (primitive := .booleanImplies) rfl w
      cases x <;> cases y <;> first | exact .orTrue (.not le) | exact .orFalse (.not le) re
  · exact assumption_compare host representation .boolean .strictNotEquals
      (symmDiff : Bool → Bool → Bool) fun (x y : Bool) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; cases x <;> cases y <;> rfl
  · exact assumption_compare host representation .boolean .strictEquals
      (bihimp : Bool → Bool → Bool) fun (x y : Bool) _ _ lr rr ↦ by
        obtain rfl := lr; obtain rfl := rr; cases x <;> cases y <;> rfl
  · exact assumption_bool2 host representation (· \ ·) fun x y le re _ w ↦ by
      cases writes_eq (primitive := .booleanDifference) rfl w
      cases x <;> cases y <;> first | exact .andFalse le | exact .andTrue le (.not re)
  · intro i t _ _ h _; rcases i with _ | ⟨_, _ | _⟩ <;> cases t <;> cases h
    rintro _ xs ⟨_, e, vs, rfl, bound, all⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
    refine ⟨.number vs.length, .member e rfl, congrArg Value.number all.length_eq, ?_⟩
    change xs.length < 2 ^ 53
    rw [← all.length_eq]; exact lt_trans bound (Nat.pow_lt_pow_right (by decide) (by decide))
  · exact assumption_fixed host representation rfl (by intro xs t; cases xs <;> rfl) (by decide)
      (computes_naturalSub host representation)
  · exact assumption_math2 host representation "min" .mathMin min rfl fun xb yb ↦
      ⟨.intrinsic (.mathMin xb yb), (Nat.min_le_left _ _).trans_lt xb⟩
  · exact assumption_math2 host representation "max" .mathMax max rfl fun xb yb ↦
      ⟨.intrinsic (.mathMax xb yb), Nat.max_lt.mpr ⟨xb, yb⟩⟩
  · intro i t _ _ h _; rcases i with _ | ⟨_, _ | _⟩ <;> cases t <;> cases h
    rintro _ _ ⟨_, listed, _, rfl, _, all⟩ _ _ ⟨_, predicate, predicateRepresents⟩ _
      ⟨_, _, ⟨⟩, ⟨⟩⟩
    exact ⟨_, .method listed rfl (.cons predicate .nil) (.intrinsic (.arrayEvery
      (every_of_forall₂ host representation
        (calls_predicate host representation predicateRepresents) all))), rfl⟩
  · intro i t _ _ h _; rcases i with _ | ⟨item, _ | _⟩ <;> cases t <;> try cases h
    cases item <;> cases h
    all_goals
      rintro _ _ ⟨_, listed, _, rfl, _, all⟩ _ x ⟨_, targeted, targetRepresents⟩ _
        ⟨_, _, ⟨⟩, ⟨⟩⟩
      refine ⟨_, .method listed rfl (.cons targeted .nil) (.intrinsic (.arrayIncludes
        (includes?_of_forall₂ (fun value y represented ↦ ?_) all))), rfl⟩
    · obtain ⟨rfl, _⟩ := targetRepresents; obtain ⟨rfl, _⟩ := represented; rfl
    · obtain rfl := targetRepresents; obtain rfl := represented; rfl
    · obtain rfl := targetRepresents; obtain rfl := represented
      dsimp only [SemanticType.Denotation] at x y
      change some (String.singleton x == String.singleton y) = some (x == y)
      rw [Option.some.injEq, Bool.eq_iff_iff]; simp [String.singleton_inj]
    · obtain ⟨rfl, _⟩ := targetRepresents; obtain ⟨rfl, _⟩ := represented; rfl
  · intro i t _ _ h _; rcases i with _ | ⟨_, _ | _⟩ <;> cases t <;> cases h
    rintro _ _ ⟨_, mapped, functionRepresents⟩ _ _ ⟨_, listed, values, rfl, bound, all⟩ _
      ⟨_, _, ⟨⟩, ⟨⟩⟩
    obtain ⟨results, maps, length, resultsRepresent⟩ := maps_of_forall₂ host representation
      (callback := _) (whole := .array values) (index := 0)
      (fun argument x represents extra ↦ by
        simpa using (representsFunction_of_represents host representation functionRepresents)
          argument x represents .undefined extra (.inl rfl)) all
    exact ⟨_, .method listed rfl (.cons mapped .nil) (.intrinsic (.arrayMap bound maps)), results,
      rfl, length ▸ bound, resultsRepresent⟩
  · refine assumption_fixed host representation rfl (by intro xs t; cases xs <;> rfl) (by decide)
      fun _ ↦ ?_
    rintro _ (cs : List Char) ⟨_, listed, _, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .stringOfCharacters) rfl w
    exact ⟨_, .method listed rfl (.cons .literal .nil)
      (.intrinsic (.arrayJoin (stringsOf?_of_forall₂ all))),
      congrArg JavaScript.Value.string (intercalate_singleton cs), by
        change (String.ofList cs).toList.length < 2 ^ 32
        rw [String.toList_ofList]
        convert bound
        exact all.length_eq.symm⟩
  · exact assumption_fixed host representation rfl (by intro xs t; cases xs <;> rfl) (by decide)
      (computes_characterToUpper host representation)
  · intro i t _ _ h _; rcases i with _ | _ <;> try cases h
    cases t with
    | array item =>
      cases item <;> cases h
      rintro _ s ⟨_, stringed, rfl, bound⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
      exact ⟨_, .method .symbol rfl (.cons stringed .nil) (.intrinsic (.arrayFrom bound)), _, rfl,
        by simpa using bound, List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl)⟩
    | _ => cases h
  · exact assumption_arrayTakeWhile host representation
  · intro i t _ _ h _; rcases i with _ | ⟨_, _ | _⟩ <;> cases h
    rintro _ _ ⟨_, folded, functionRepresents⟩ _ _ ⟨_, initialized, initialRepresents⟩
      _ _ ⟨_, listed, values, rfl, _, all⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
    obtain ⟨result, reduces, resultRepresents⟩ := reduces_of_forall₂ host representation
      (whole := .array values) (index := 0)
      (fun before y represents argument x argumentRepresents extra ↦ by
        simpa using (representsFunction_of_represents host representation functionRepresents)
          before y represents argument x argumentRepresents .undefined extra (.inl rfl))
      initialRepresents all
    exact ⟨result, .method listed rfl (.cons folded (.cons initialized .nil))
      (.intrinsic (.arrayReduce reduces)), resultRepresents⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
    exact ⟨_, evaluates_mod host le re xb yb, congrArg Value.number rfl,
      lt_of_le_of_lt (Nat.mod_le x y) xb⟩
  · intro i t _ _ h _; rcases i with _ | ⟨item, _ | _⟩ <;> cases t <;> cases h
    rintro _ (xs : List (item.Denotation interpretation.types)) ⟨_, e, vs, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .arraySize) rfl w
    have size : xs.toArray.size = xs.length := List.size_toArray
    exact ⟨_, .member e rfl, congrArg Value.number (all.length_eq.trans size.symm), by
      change xs.toArray.size < 2 ^ 53
      rw [size, ← all.length_eq]
      exact lt_trans bound (by decide)⟩

/-- Gives the primitives whose assumptions the assumption of a primitive follows from: the three
that the rule of the total quotient of two rational numbers composes, and the primitive itself
otherwise. -/
def grounds : Primitive → List Primitive
  | .rationalQuotient => [.optionGetD, .rationalDivide, .rationalLiteral]
  | primitive => [primitive]

/-- A primitive satisfies its assumption wherever every primitive that it rests on and whose
assumption the model does not prove satisfies its own. -/
theorem assumption_of_grounds {primitive : Primitive}
    (grounded : ∀ ground ∈ grounds primitive, ground ∉ provedPrimitives →
      Assumption host representation ground) :
    Assumption host representation primitive := by
  have holds : ∀ ground ∈ grounds primitive, Assumption host representation ground :=
    fun ground member ↦ if proved : ground ∈ provedPrimitives then
      assumption_of_proved host representation proved else grounded ground member proved
  by_cases quotient : primitive = .rationalQuotient
  · subst primitive
    refine assumption_fixed host representation rfl (by intro xs t; cases xs <;> rfl) (by decide)
      fun env ↦ ?_
    intro _ (x : ℚ) lc _ (y : ℚ) rc _ w; cases writes_eq (primitive := .rationalQuotient) rfl w
    have divSig : Primitive.rationalDivide.signature? interpretation [] (.option .rational) =
        some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalDivide).down⟩ := by
      change Primitive.fixedAt? interpretation.types .rationalDivide [] (.option .rational) = _
      rw [Primitive.fixedAt?, show Primitive.fixedSignature? interpretation.types .rationalDivide =
        some ⟨.option .rational, .ofList [.rational, .rational],
          (Primitive.denote.{0} .rationalDivide).down⟩ from rfl]
      simp
    have divC := holds .rationalDivide (by simp [grounds]) [] (.option .rational)
      (.ofList [.rational, .rational]) (Primitive.denote.{0} .rationalDivide).down divSig env
      _ x lc _ y rc _ ⟨_, _, rfl, rfl⟩
    have zeroC := holds .rationalLiteral (by simp [grounds]) env 0 _ ⟨_, _, rfl, rfl⟩
    have total :
        Primitive.denote.{0} .optionGetD _ ((Primitive.denote.{0} .rationalDivide).down x y)
          ((Primitive.denote.{0} .rationalLiteral).down 0) =
        (Primitive.denote.{0} .rationalQuotient).down x y := by
      change (Rat.div? x y).getD ((0 : ℕ) : Rat) = (x / y : Rat)
      unfold Rat.div?; split <;> simp [*, Rat.div_def, Rat.inv_def]
    exact total ▸ holds .optionGetD (by simp [grounds]) [] .rational
      (.ofList [.option .rational, .rational]) _ rfl env
      _ _ divC _ _ zeroC _ ⟨_, _, rfl, rfl⟩
  · exact holds primitive (by simp [grounds])

end Translator.Certificate
