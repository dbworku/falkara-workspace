/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Template

import Mathlib.Data.List.TakeWhile

import all Binding.Effect.Rules
import all TypeScript.Template

/-!
# Assumption

The module proves the assumption of every rule of Effect whose template is an operator, a literal,
or a call of a built-in object of JavaScript from the model alone, but for the sum and the product
of two natural numbers, which may lie beyond $`2^{53}` where the numbers lie below it, and the
string of a string followed by a character, which may hold $`2^{32}` code points where the string
holds fewer, and derives {name}`Translator.Core.Primitive.rationalQuotient` from its component
assumptions.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- Gives the primitives whose assumptions the certificate proves directly from the JavaScript
model. -/
def provedPrimitives : List Primitive :=
  [.booleanTrue, .booleanFalse, .booleanAnd, .booleanNot, .naturalLessEqual, .characterEquals,
    .characterNotEquals, .booleanOr, .booleanCond, .booleanImplies, .booleanExclusiveOr,
    .booleanEquivalent, .booleanDifference, .arrayLength, .naturalEquals, .naturalNotEquals,
    .naturalLessThan, .naturalSub, .naturalMin, .naturalMax, .arrayEvery, .arrayContains,
    .arrayMap, .stringOfCharacters, .characterToUpper, .stringCharacters, .arrayTakeWhile,
    .arrayFoldl, .naturalMod]

/-- Every primitive in {name}`provedPrimitives` satisfies its assumption in the JavaScript model. -/
theorem assumption_of_proved {primitive : Primitive} (h : primitive ∈ provedPrimitives) :
    Assumption host representation primitive := by
  simp only [provedPrimitives, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ w; cases writes_eq (primitive := .booleanTrue) rfl w; exact ⟨_, .literal, rfl⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ w; cases writes_eq (primitive := .booleanFalse) rfl w; exact ⟨_, .literal, rfl⟩
  · exact assumption_bool2 host representation (· && ·) fun x _ le re _ w ↦ by
      cases writes_eq (primitive := .booleanAnd) rfl w
      cases x <;> first | exact .andFalse le | exact .andTrue le re
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ _ ⟨_, e, r⟩ _ w
    cases writes_eq (primitive := .booleanNot) rfl w; obtain rfl := r; exact ⟨_, .not e, rfl⟩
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
    intro _ xs ⟨_, e, r⟩ _ w; cases writes_eq (primitive := .arrayLength) rfl w
    obtain ⟨vs, rfl, bound, all⟩ := r
    refine ⟨.number vs.length, .member e rfl, congrArg Value.number all.length_eq, ?_⟩
    change xs.length < 2 ^ 53
    rw [← all.length_eq]; exact lt_trans bound (Nat.pow_lt_pow_right (by decide) (by decide))
  · exact assumption_compare host representation .natural .strictEquals
      (fun (a b : ℕ) ↦ decide (a = b)) fun (_ _ : ℕ) _ _ lr rr ↦ by
        obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
  · exact assumption_compare host representation .natural .strictNotEquals
      (fun (a b : ℕ) ↦ decide (a ≠ b)) fun (_ _ : ℕ) _ _ lr rr ↦ by
        obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr
        simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
  · exact assumption_compare host representation .natural .lessThan (fun (a b : ℕ) ↦ decide (a < b))
      fun (_ _ : ℕ) _ _ lr rr ↦ by obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr; rfl
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
    cases writes_eq (primitive := .naturalSub) rfl w
    have bounded : x - y < 2 ^ 53 := lt_of_le_of_lt (Nat.sub_le x y) xb
    by_cases order : y ≤ x
    · exact ⟨_, .conditionalTrue (.compare re le (by simp [compare?, order]))
        (.arithmetic le re (by simp [arithmetic?, order]) xb yb bounded), rfl, bounded⟩
    · exact ⟨_, .conditionalFalse (.compare re le (by simp [compare?, order])) .literal,
        by simp [Value.ofLiteral, Primitive.denote, Nat.sub_eq_zero_of_le (Nat.le_of_not_le order)],
        bounded⟩
  · exact assumption_math2 host representation "min" .mathMin min rfl fun xb yb ↦
      ⟨.intrinsic (.mathMin xb yb), (Nat.min_le_left _ _).trans_lt xb⟩
  · exact assumption_math2 host representation "max" .mathMax max rfl fun xb yb ↦
      ⟨.intrinsic (.mathMax xb yb), Nat.max_lt.mpr ⟨xb, yb⟩⟩
  · intro i t _ _ h _; rcases i with _ | ⟨_, _ | _⟩ <;> cases t <;> cases h
    intro _ _ ⟨_, listed, listRep⟩ _ _ ⟨_, predicate, predicateRepresents⟩ _ w
    cases writes_eq (primitive := .arrayEvery) rfl w; obtain ⟨_, rfl, _, all⟩ := listRep
    exact ⟨_, .method listed rfl (.cons predicate .nil) (.intrinsic (.arrayEvery
      (every_of_forall₂ host representation
        (calls_predicate host representation predicateRepresents) all))), rfl⟩
  · intro i t _ _ h _; rcases i with _ | ⟨item, _ | _⟩ <;> cases t <;> try cases h
    cases item <;> cases h
    all_goals
      intro _ _ ⟨_, listed, listRep⟩ _ x ⟨_, targeted, targetRepresents⟩ _ w
      cases writes_eq (primitive := .arrayContains) rfl w; obtain ⟨_, rfl, _, all⟩ := listRep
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
    intro _ _ ⟨_, mapped, functionRepresents⟩ _ _ ⟨_, listed, listRep⟩ _ w
    cases writes_eq (primitive := .arrayMap) rfl w; obtain ⟨values, rfl, bound, all⟩ := listRep
    obtain ⟨results, maps, length, resultsRepresent⟩ := maps_of_forall₂ host representation
      (callback := _) (whole := .array values) (index := 0)
      (fun argument x represents extra ↦ by
        simpa using (representsFunction_of_represents host representation functionRepresents)
          argument x represents .undefined extra (.inl rfl)) all
    exact ⟨_, .method listed rfl (.cons mapped .nil) (.intrinsic (.arrayMap bound maps)), results,
      rfl, length ▸ bound, resultsRepresent⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ (cs : List Char) ⟨_, listed, listRep⟩ _ w
    cases writes_eq (primitive := .stringOfCharacters) rfl w; obtain ⟨_, rfl, bound, all⟩ := listRep
    exact ⟨_, .method listed rfl (.cons .literal .nil)
      (.intrinsic (.arrayJoin (stringsOf?_of_forall₂ all))),
      congrArg JavaScript.Value.string (intercalate_singleton cs),
      by simpa [Primitive.denote] using all.length_eq ▸ bound⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ (c : Char) ⟨_, evaluated, rep⟩ _ w
    cases writes_eq (primitive := .characterToUpper) rfl w; obtain rfl := rep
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
  · intro i t _ _ h _; rcases i with _ | _ <;> try cases h
    cases t with
    | array item =>
      cases item <;> cases h
      intro _ s ⟨_, stringed, rfl, bound⟩ _ w
      cases writes_eq (primitive := .stringCharacters) rfl w
      exact ⟨_, .method .symbol rfl (.cons stringed .nil) (.intrinsic (.arrayFrom bound)), _, rfl,
        by simpa using bound, List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl)⟩
    | _ => cases h
  · intro i t _ _ h env; rcases i with _ | _ <;> cases t <;> cases h
    rename_i item
    intro _ p ⟨predVal, predicate, predicateRepresents⟩ _ xs ⟨_, listed, listRep⟩ _ w
    cases writes_eq (primitive := .arrayTakeWhile) rfl w
    obtain ⟨values, rfl, bound, all⟩ := listRep
    have called := calls_predicate host representation predicateRepresents
    let innerEnv : Environment := [("predicate", predVal), ("values", .array values)] ++ env
    have valsEval : Evaluates host innerEnv (.identifier "values") (.array values) :=
      .identifier rfl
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
  · intro i t _ _ h _; rcases i with _ | ⟨_, _ | _⟩ <;> cases h
    intro _ _ ⟨_, folded, functionRepresents⟩ _ _ ⟨_, initialized, initialRepresents⟩
      _ _ ⟨_, listed, listRep⟩ _ w
    cases writes_eq (primitive := .arrayFoldl) rfl w; obtain ⟨values, rfl, _, all⟩ := listRep
    obtain ⟨result, reduces, resultRepresents⟩ := reduces_of_forall₂ host representation
      (whole := .array values) (index := 0)
      (fun before y represents argument x argumentRepresents extra ↦ by
        simpa using (representsFunction_of_represents host representation functionRepresents)
          before y represents argument x argumentRepresents .undefined extra (.inl rfl))
      initialRepresents all
    exact ⟨result, .method listed rfl (.cons folded (.cons initialized .nil))
      (.intrinsic (.arrayReduce reduces)), resultRepresents⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    intro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
    cases writes_eq (primitive := .naturalMod) rfl w
    by_cases zero : y = 0
    · subst zero
      exact ⟨_, .conditionalTrue (.compare re .literal (by simp [compare?, strictlyEqual?,
        Value.ofLiteral])) le, by simp [Primitive.denote], by simpa [Primitive.denote] using xb⟩
    · have bounded : x % y < 2 ^ 53 := lt_of_le_of_lt (Nat.mod_le x y) xb
      exact ⟨_, .conditionalFalse (.compare re .literal (by simp [compare?, strictlyEqual?,
        Value.ofLiteral, zero])) (.arithmetic le re (by simp [arithmetic?, zero]) xb yb bounded),
        rfl, bounded⟩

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
  cases primitive
  case rationalQuotient =>
    intro i t _ _ h env; cases i <;> cases t <;> cases h
    intro _ (x : ℚ) lc _ (y : ℚ) rc _ w; cases writes_eq (primitive := .rationalQuotient) rfl w
    have divC := holds .rationalDivide (by simp [grounds]) [] (.option .rational) _ _ rfl env
      _ x lc _ y rc _ ⟨_, _, rfl, rfl⟩
    have zeroC := holds .rationalLiteral (by simp [grounds]) env 0 _ ⟨_, _, rfl, rfl⟩
    have total :
        Primitive.denote.{0} .optionGetD _ ((Primitive.denote.{0} .rationalDivide).down x y)
          ((Primitive.denote.{0} .rationalLiteral).down 0) =
        (Primitive.denote.{0} .rationalQuotient).down x y := by
      change (Rat.div? x y).getD ((0 : ℕ) : Rat) = (x / y : Rat)
      unfold Rat.div?; split <;> simp [*, Rat.div_def, Rat.inv_def]
    exact total ▸ holds .optionGetD (by simp [grounds]) [] .rational _ _ rfl env
      _ _ divC _ _ zeroC _ ⟨_, _, rfl, rfl⟩
  all_goals exact holds _ (by simp [grounds])

end Translator.Certificate
