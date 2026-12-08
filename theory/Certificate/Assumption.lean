/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Representation
import Mathlib.Data.List.TakeWhile
import all Binding.Effect.Rules
import all Init.Data.FloatArray.Basic
import all TypeScript.Template

/-!
# Assumption

The module proves the assumption of every rule of Effect whose template is an operator, a literal,
or a call of a built-in object of JavaScript from the model alone, but for the sum, the product,
and the quotient of two natural numbers, which may lie beyond $`2^{53}` where the numbers lie below
it or divide by non-zero numbers outside the integer arithmetic rules of the model, and the string
of a string followed by a character, which may hold $`2^{32}` code points where the string holds
fewer, and derives {name}`Translator.Core.Primitive.rationalQuotient` from its component
assumptions.

## Template

The module proves what the rules of Effect write and how the calls of the built-in objects of
JavaScript that their templates make evaluate: the expression that a rule writes is the template
instantiated at the arguments, the boolean and comparing operators and the binary methods of
{lit}`Math` meet their assumptions, and a callback that represents a function, called by
{lit}`every`, {lit}`map`, {lit}`reduce`, or {lit}`findIndex` over an array whose elements represent
a list, gives values that represent what the function gives at the elements.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- Extracts the instantiated expression from a {name}`Writes` witness for an implemented rule. -/
theorem writes_eq {primitive : Primitive} {template : TypeScript.Template}
    {trust : Target.Trust} {arguments : List TypeScript.Expression}
    {expression : TypeScript.Expression}
    (ruled : Effect.rule primitive = .implemented template trust)
    (writes : Writes primitive arguments expression) :
    template.instantiate arguments = .ok expression := by
  obtain ⟨_, _, same, instantiated⟩ := writes
  rw [ruled, Target.Rule.implemented.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact instantiated

/-- A binary boolean primitive whose lowered template evaluates to its denotation satisfies its
assumption. -/
theorem assumption_bool2 {primitive : Primitive} (f : Bool → Bool → Bool)
    (eval : ∀ {env lx rx} (x y : Bool),
      Evaluates host env lx (.boolean x) → Evaluates host env rx (.boolean y) →
      ∀ expr, Writes primitive [lx, rx] expr → Evaluates host env expr (.boolean (f x y)))
    (notLit : primitive ≠ .rationalLiteral := by decide)
    (sig : ∀ inferred type, primitive.signature? interpretation inferred type =
      match inferred, type with
      | [], .boolean => some ⟨.ofList [.boolean, .boolean], f⟩
      | _, _ => none := by intro i t; cases i <;> cases t <;> rfl) :
    Assumption host representation primitive := by
  simp only [Assumption, notLit, ↓reduceIte]
  intro i t _ _ h _; rw [sig] at h; cases i <;> cases t <;> cases h
  intro _ x ⟨_, le, rfl⟩ _ y ⟨_, re, rfl⟩ _ w
  exact ⟨_, eval x y le re _ w, rfl⟩

/-- The rule of conditional choice writes {lit}`? :`, so its assumption holds in the model. -/
theorem assumption_booleanCond : Assumption host representation .booleanCond := by
  intro i _ _ _ h _; cases i <;> cases h
  intro _ c ⟨_, ce, rfl⟩ _ _ ⟨_, te, tr⟩ _ _ ⟨_, fe, fr⟩ _ w
  cases writes_eq (primitive := .booleanCond) rfl w
  cases c; · exact ⟨_, .conditionalFalse ce fe, fr⟩
  · exact ⟨_, .conditionalTrue ce te, tr⟩

/-- A binary comparison primitive whose operator matches its denotation in JavaScript satisfies its
assumption. -/
theorem assumption_compare {primitive : Primitive} (domain : SemanticType)
    (operator : TypeScript.BinaryOperator)
    (f : domain.Denotation interpretation.types → domain.Denotation interpretation.types → Bool)
    (agrees : ∀ (x y : domain.Denotation interpretation.types) lv rv,
      Represents host representation domain lv x → Represents host representation domain rv y →
      JavaScript.compare? operator lv rv = some (f x y))
    (notLit : primitive ≠ .rationalLiteral := by decide)
    (ruled : ∃ trust, Effect.rule primitive =
      .implemented (.binary operator (.argument 0) (.argument 1)) trust := by exact ⟨_, rfl⟩)
    (sig : ∀ inferred type, primitive.signature? interpretation inferred type =
      match inferred, type with
      | [], .boolean => some ⟨.ofList [domain, domain], f⟩
      | _, _ => none := by intro i t; cases i <;> cases t <;> rfl) :
    Assumption host representation primitive := by
  simp only [Assumption, notLit, ↓reduceIte]
  intro i t _ _ h _; rw [sig] at h; cases i <;> cases t <;> cases h
  intro _ x ⟨lv, le, lr⟩ _ y ⟨rv, re, rr⟩ _ w
  obtain ⟨_, r⟩ := ruled; cases writes_eq r w
  exact ⟨_, .compare le re (agrees x y lv rv lr rr), rfl⟩

/-- A binary {lit}`Math` primitive on natural numbers below $`2^{53}` satisfies its
assumption. -/
theorem assumption_math2 {primitive : Primitive} (method : String) (intrinsic : Intrinsic)
    (f : ℕ → ℕ → ℕ)
    (prop : host.Property (.intrinsic .math) method (.intrinsic intrinsic))
    (call : ∀ {x y : ℕ}, x < 2 ^ 53 → y < 2 ^ 53 →
      Calls host (.intrinsic intrinsic) (.intrinsic .math) [.number x, .number y] (.number (f x y))
        ∧ f x y < 2 ^ 53)
    (notLit : primitive ≠ .rationalLiteral := by decide)
    (ruled : ∃ trust, Effect.rule primitive =
      .implemented (.method (.symbol (.global "Math")) method [.argument 0, .argument 1]) trust :=
      by exact ⟨_, rfl⟩)
    (sig : ∀ inferred type, primitive.signature? interpretation inferred type =
      match inferred, type with
      | [], .natural => some ⟨.ofList [.natural, .natural], f⟩
      | _, _ => none := by intro i t; cases i <;> cases t <;> rfl) :
    Assumption host representation primitive := by
  simp only [Assumption, notLit, ↓reduceIte]
  intro i t _ _ h _; rw [sig] at h; cases i <;> cases t <;> cases h
  intro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
  obtain ⟨_, r⟩ := ruled; cases writes_eq r w
  obtain ⟨called, bounded⟩ := call xb yb
  exact ⟨_, .method .symbol prop (.cons le (.cons re .nil)) called, rfl, bounded⟩

/-- A callback that represents a function into the booleans gives, at the elements that represent
a list, whether the function holds of every element. -/
theorem every_of_forall₂ {item : SemanticType} {callback whole : Value}
    {p : item.Denotation interpretation.types → Bool}
    (called : ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (p x))) :
    ∀ {index : ℕ} {values : List Value} {xs : List (item.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation item) values xs →
      ArrayFold everyIteration Calls host callback whole index () values (xs.all p)
  | _, [], [], .nil => .nil rfl
  | index, value :: _, x :: _, .cons represents rest => by
    cases holds : p x
    · simp only [List.all_cons, holds, Bool.false_and]
      exact .stop (holds ▸ called value x represents [.number index, whole]) rfl
    · simp only [List.all_cons, holds, Bool.true_and]
      exact .next (combine := id) (holds ▸ called value x represents [.number index, whole]) rfl
        (every_of_forall₂ called rest)

/-- A callback that represents a function gives, at the elements that represent a list, values
that represent the map of the function over the list. -/
theorem maps_of_forall₂ {domain codomain : SemanticType} {callback whole : Value}
    {f : domain.Denotation interpretation.types → codomain.Denotation interpretation.types}
    (called : ∀ argument x, Represents host representation domain argument x → ∀ extra,
      ∃ result, Calls host callback .undefined (argument :: extra) result ∧
        Represents host representation codomain result (f x)) :
    ∀ {index : ℕ} {values : List Value} {xs : List (domain.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation domain) values xs →
      ∃ results, ArrayFold mapIteration Calls host callback whole index () values results ∧
        results.length = values.length ∧
        List.Forall₂ (Represents host representation codomain) results (xs.map f)
  | _, [], [], .nil => ⟨[], .nil rfl, rfl, .nil⟩
  | index, value :: _, x :: _, .cons represents rest => by
    obtain ⟨result, call, resultRepresents⟩ := called value x represents [.number index, whole]
    obtain ⟨results, maps, length, all⟩ := maps_of_forall₂ called rest
    exact ⟨result :: results, .next (combine := List.cons result) call rfl maps, by simp [length],
      .cons resultRepresents all⟩

/-- A value representing a unary predicate evaluates to its boolean on any represented argument and
trailing arguments. -/
theorem calls_predicate {item : SemanticType} {callback : Value}
    {p : item.Denotation interpretation.types → Bool}
    (represented : Represents host representation (.unary item .boolean) callback p) :
    ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (p x)) :=
  fun argument x represents extra ↦ by
    obtain ⟨_, call, rfl⟩ := (representsFunction_of_represents host representation represented)
      argument x represents .undefined extra (.inl rfl)
    simpa using call

/-- An array whose elements represent a list holds a value that represents a value where the list
contains it, as the strict equality of the value and every element is the equality of Lean. -/
theorem includes?_of_forall₂ {α : Type} {_ : BEq α} {represents : Value → α → Prop}
    {target : Value} {x : α}
    (compared : ∀ value y, represents value y → sameValueZero? target value = some (x == y)) :
    ∀ {values : List Value} {xs : List α}, List.Forall₂ represents values xs →
      includes? target values = some (xs.contains x)
  | [], [], .nil => rfl
  | value :: _, y :: _, .cons represented rest => by
    simp only [includes?, compared value y represented, Option.bind_eq_bind, Option.bind_some,
      List.contains_cons, includes?_of_forall₂ compared rest]
    cases x == y <;> rfl

/-- A callback that represents a function of two parameters gives, from a value that represents an
initial value on, at the elements that represent a list, a value that represents the left fold of
the function over the list from the initial value. -/
theorem reduces_of_forall₂ {accumulator item : SemanticType} {callback whole : Value}
    {f : accumulator.Denotation interpretation.types → item.Denotation interpretation.types →
      accumulator.Denotation interpretation.types}
    (called : ∀ before y, Represents host representation accumulator before y →
      ∀ argument x, Represents host representation item argument x → ∀ extra,
        ∃ result, Calls host callback .undefined (before :: argument :: extra) result ∧
          Represents host representation accumulator result (f y x)) :
    ∀ {index : ℕ} {initial : Value} {y : accumulator.Denotation interpretation.types}
      {values : List Value} {xs : List (item.Denotation interpretation.types)},
      Represents host representation accumulator initial y →
      List.Forall₂ (Represents host representation item) values xs →
      ∃ result, ArrayFold reduceIteration Calls host callback whole index initial values result ∧
        Represents host representation accumulator result (xs.foldl f y)
  | _, _, _, [], [], represented, .nil => ⟨_, .nil rfl, represented⟩
  | index, initial, y, value :: _, x :: _, represented, .cons elementRepresents rest => by
    obtain ⟨next, call, nextRepresents⟩ :=
      called initial y represented value x elementRepresents [.number index, whole]
    obtain ⟨result, reduces, resultRepresents⟩ := reduces_of_forall₂ called nextRepresents rest
    exact ⟨result, .next (combine := id) call rfl reduces, resultRepresents⟩

/-- The strings of one code point each, joined, are the string of the code points. -/
theorem intercalate_singleton (characters : List Char) :
    "".intercalate (characters.map String.singleton) = String.ofList characters := by
  apply String.ext
  simp only [String.toList_intercalate, List.map_map, String.toList_ofList]
  induction characters with
  | nil => rfl
  | cons _ rest _ => cases rest <;> simp_all [List.intercalate]

/-- The array of the strings of the code points of the elements of a list of characters. -/
theorem stringsOf?_of_forall₂ : ∀ {values : List Value} {characters : List Char},
    List.Forall₂ (fun value c ↦ value = .string (String.singleton c)) values characters →
    stringsOf? values = some (characters.map String.singleton)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons rfl rest => by simp [stringsOf?, stringsOf?_of_forall₂ rest]

/-- The code units of UTF-16 of a character from {lit}`a` to {lit}`z`, and beyond the order of
{lit}`a` and of {lit}`z` otherwise: whether {lit}`'a' <= c` and {lit}`c <= 'z'` hold of the string
of a character. -/
theorem compare?_letter (character : Char) :
    compare? .lessEqual (.string "a") (.string (String.singleton character)) =
        some (decide (97 ≤ character.toNat)) ∧
      (97 ≤ character.toNat → compare? .lessEqual (.string (String.singleton character))
        (.string "z") = some (decide (character.toNat ≤ 122))) := by
  have units : codeUnitsOf (String.singleton character) =
      if character.toNat < 0x10000 then [character.toNat]
      else [0xD800 + (character.toNat - 0x10000) / 0x400,
        0xDC00 + (character.toNat - 0x10000) % 0x400] := by
    simp [codeUnitsOf]
  simp only [compare?, units, Option.some.injEq, decide_eq_decide]
  refine ⟨?_, fun _ ↦ ?_⟩ <;> split <;>
    simp [show codeUnitsOf "a" = [97] from rfl, show codeUnitsOf "z" = [122] from rfl,
      List.cons_le_cons_iff] <;> omega

/-- A callback that negates a predicate failing somewhere on a list finds the length of the prefix
of the elements of which the predicate holds, and the elements that represent the list up to that
index represent the prefix. -/
theorem findsIndex_of_forall₂ {item : SemanticType} {callback whole : Value}
    {p : item.Denotation interpretation.types → Bool}
    (called : ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (!p x))) :
    ∀ {index : ℕ} {values : List Value} {xs : List (item.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation item) values xs → xs.all p = false →
      ∃ found, ArrayFold findIndexIteration Calls host callback whole index () values
        (index + found) ∧
        List.Forall₂ (Represents host representation item) (values.take found) (xs.takeWhile p)
  | _, _, _, .nil, failed => by simp at failed
  | index, value :: _, x :: _, .cons represents rest, failed => by
    cases holds : p x
    · refine ⟨0, ?_, by simp [holds]⟩
      exact .stop (reply := .boolean true)
        (by simpa [holds, findIndexIteration] using
          called value x represents [.number index, whole]) rfl
    · obtain ⟨found, foundRest, prefixRepresents⟩ :=
        findsIndex_of_forall₂ (index := index + 1) (whole := whole) called rest
          (by simpa [holds] using failed)
      exact ⟨found + 1, .next (reply := .boolean false) (combine := id)
        (by simpa [holds, findIndexIteration] using
          called value x represents [.number index, whole])
        rfl (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using foundRest),
        by simpa [holds] using List.Forall₂.cons represents prefixRepresents⟩

end Translator.Certificate

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The assumptions of the operations on booleans, strings, lists and natural numbers. -/
private theorem assumption_of_data {primitive : Primitive} (h : primitive ∈ Effect.dataPrimitives) :
    Assumption host representation primitive := by
  simp only [Effect.dataPrimitives, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ ⟨_, _, ⟨⟩, ⟨⟩⟩; exact ⟨_, .literal, rfl⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ ⟨_, _, ⟨⟩, ⟨⟩⟩; exact ⟨_, .literal, rfl⟩
  · exact assumption_bool2 host representation (· && ·) fun x _ le re _ w ↦ by
      cases writes_eq (primitive := .booleanAnd) rfl w
      cases x <;> first | exact .andFalse le | exact .andTrue le re
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ _ ⟨_, e, rfl⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩; exact ⟨_, .not e, rfl⟩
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
    rintro _ xs ⟨_, e, vs, rfl, bound, all⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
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
    rintro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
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
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ (cs : List Char) ⟨_, listed, _, rfl, bound, all⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
    exact ⟨_, .method listed rfl (.cons .literal .nil)
      (.intrinsic (.arrayJoin (stringsOf?_of_forall₂ all))),
      congrArg JavaScript.Value.string (intercalate_singleton cs),
      by simpa [Primitive.denote] using all.length_eq ▸ bound⟩
  · intro i t _ _ h _; cases i <;> cases t <;> cases h
    rintro _ (c : Char) ⟨_, evaluated, rfl⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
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
      rintro _ s ⟨_, stringed, rfl, bound⟩ _ ⟨_, _, ⟨⟩, ⟨⟩⟩
      exact ⟨_, .method .symbol rfl (.cons stringed .nil) (.intrinsic (.arrayFrom bound)), _, rfl,
        by simpa using bound, List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl)⟩
    | _ => cases h
  · intro i t _ _ h env; rcases i with _ | _ <;> cases t <;> cases h
    rename_i item
    rintro _ p ⟨predVal, predicate, predicateRepresents⟩ _ xs ⟨_, listed, values, rfl, bound, all⟩ _
      ⟨_, _, ⟨⟩, ⟨⟩⟩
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
    by_cases zero : y = 0
    · subst zero
      exact ⟨_, .conditionalTrue (.compare re .literal (by simp [compare?, strictlyEqual?,
        Value.ofLiteral])) le, by simp [Primitive.denote], by simpa [Primitive.denote] using xb⟩
    · have bounded : x % y < 2 ^ 53 := lt_of_le_of_lt (Nat.mod_le x y) xb
      exact ⟨_, .conditionalFalse (.compare re .literal (by simp [compare?, strictlyEqual?,
        Value.ofLiteral, zero])) (.arithmetic le re (by simp [arithmetic?, zero]) xb yb bounded),
        rfl, bounded⟩

/-- The comparisons agree with the JavaScript operators on represented values. -/
private theorem assumption_of_numericComparison {primitive : Primitive}
    (member : primitive ∈ Effect.numericComparisons) :
    Assumption host representation primitive := by
  simp only [Effect.numericComparisons, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply assumption_compare host representation .integer .strictEquals
      (fun (a b : ℤ) ↦ decide (a = b))
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
    omega
  · apply assumption_compare host representation .integer .strictNotEquals
      (fun (a b : ℤ) ↦ decide (a ≠ b))
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?, strictlyEqual?, Bool.beq_eq_decide_eq]
    omega
  · apply assumption_compare host representation .integer .lessThan
      (fun (a b : ℤ) ↦ decide (a < b))
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?] <;> omega
  · apply assumption_compare host representation .integer .lessEqual
      (fun (a b : ℤ) ↦ decide (a ≤ b))
    rintro (a b : ℤ) _ _ ⟨rfl, _⟩ ⟨rfl, _⟩
    cases a <;> cases b <;> simp [Value.ofInt, compare?] <;> omega
  · apply assumption_compare host representation .uint8 .strictEquals
      (fun (a b : UInt8) ↦ decide (a = b))
    rintro (a b : UInt8) _ _ ⟨⟩ ⟨⟩
    simpa [compare?, strictlyEqual?, Bool.beq_eq_decide_eq] using
      (UInt8.toNat_inj (a := a) (b := b))
  · apply assumption_compare host representation .uint8 .strictNotEquals
      (fun (a b : UInt8) ↦ decide (a ≠ b))
    rintro (a b : UInt8) _ _ ⟨⟩ ⟨⟩
    simpa [compare?, strictlyEqual?, Bool.beq_eq_decide_eq] using
      (UInt8.toNat_inj (a := a) (b := b))
  · apply assumption_compare host representation .uint8 .lessThan
      (fun (a b : UInt8) ↦ decide (a < b))
    rintro (a b : UInt8) _ _ ⟨⟩ ⟨⟩
    rfl
  · apply assumption_compare host representation .uint8 .lessEqual
      (fun (a b : UInt8) ↦ decide (a ≤ b))
    rintro (a b : UInt8) _ _ ⟨⟩ ⟨⟩
    rfl
  · apply assumption_compare host representation .uint32 .strictEquals
      (fun (a b : UInt32) ↦ decide (a = b))
    rintro (a b : UInt32) _ _ ⟨⟩ ⟨⟩
    simpa [compare?, strictlyEqual?, Bool.beq_eq_decide_eq] using
      (UInt32.toNat_inj (a := a) (b := b))
  · apply assumption_compare host representation .uint32 .strictNotEquals
      (fun (a b : UInt32) ↦ decide (a ≠ b))
    rintro (a b : UInt32) _ _ ⟨⟩ ⟨⟩
    simpa [compare?, strictlyEqual?, Bool.beq_eq_decide_eq] using
      (UInt32.toNat_inj (a := a) (b := b))
  · apply assumption_compare host representation .uint32 .lessThan
      (fun (a b : UInt32) ↦ decide (a < b))
    rintro (a b : UInt32) _ _ ⟨⟩ ⟨⟩
    rfl
  · apply assumption_compare host representation .uint32 .lessEqual
      (fun (a b : UInt32) ↦ decide (a ≤ b))
    rintro (a b : UInt32) _ _ ⟨⟩ ⟨⟩
    rfl
  · apply assumption_compare host representation .float .strictEquals
      (fun (a b : Float) ↦ a == b)
    rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl
  · apply assumption_compare host representation .float .strictNotEquals
      (fun (a b : Float) ↦ a != b)
    rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl
  · apply assumption_compare host representation .float .lessThan
      (fun (a b : Float) ↦ decide (a < b))
    rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl
  · apply assumption_compare host representation .float .lessEqual
      (fun (a b : Float) ↦ decide (a ≤ b))
    rintro _ _ _ _ ⟨⟩ ⟨⟩; rfl

/-- Binary64 arithmetic, width-preserving conversions and lengths satisfy their rules. -/
private theorem assumption_of_numericOperation {primitive : Primitive}
    (member : primitive ∈ Effect.numericOperations) :
    Assumption host representation primitive := by
  simp only [Effect.numericOperations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro inferred type _ _ h environment
    cases inferred <;> cases type <;> cases h
  · rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .floatAdd) rfl w
    exact ⟨_, .floatArithmetic le re rfl, rfl⟩
  · rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .floatSub) rfl w
    exact ⟨_, .floatArithmetic le re rfl, rfl⟩
  · rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .floatMul) rfl w
    exact ⟨_, .floatArithmetic le re rfl, rfl⟩
  · rintro _ _ ⟨_, le, rfl⟩ _ _ ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .floatDiv) rfl w
    exact ⟨_, .floatArithmetic le re rfl, rfl⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .floatNegate) rfl w
    exact ⟨_, .floatNegate e, rfl⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .floatFloor) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathFloor), rfl⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .floatCeil) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathCeil), rfl⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .floatAbsolute) rfl w
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic .mathAbs), rfl⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint8ToNatural) rfl w
    exact ⟨_, e, rfl, lt_trans (UInt8.toNat_lt x) (by decide)⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ToNatural) rfl w
    exact ⟨_, e, rfl, lt_trans (UInt32.toNat_lt x) (by decide)⟩
  · rintro _ x ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint8ToUInt32) rfl w
    exact ⟨_, e, rfl⟩
  · rintro _ x ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .integerOfNatural) rfl w
    exact ⟨_, e, rfl, bound⟩
  · rintro _ x ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .byteArraySize) rfl w
    exact ⟨_, .member e rfl, rfl, lt_trans bound (by decide)⟩
  · rintro _ x ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .floatArraySize) rfl w
    exact ⟨_, .member e rfl, rfl, lt_trans bound (by decide)⟩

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

/-- Masking an exact natural by 255 is its projection to an eight-bit residue. -/
private theorem byte_of_number {environment : Environment} {expression : TypeScript.Expression}
    {n : Nat} (ev : Evaluates host environment expression (.number n)) :
    Evaluates host environment (.binary .bitwiseAnd expression (.literal (.number 255)))
      (.number (n % 256)) := by
  apply Evaluates.bitwise ev .literal
  have mask : n % 2 ^ 32 &&& 255 = n % 256 := by
    rw [show 255 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod_of_dvd _ (by decide)
  change some (Value.signedWord (n % 2 ^ 32 &&& 255)) = _
  rw [mask]
  exact congrArg some (signedWord_byte n.toUInt8)

/-- The low-word projections realize the word operators on represented arguments. -/
private theorem assumption_of_word {primitive : Primitive}
    (member : primitive ∈ Effect.wordOperations) :
    Assumption host representation primitive := by
  simp only [Effect.wordOperations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro inferred type _ _ h environment
    cases inferred <;> cases type <;> cases h
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8And) rfl w
    have bits : bitwise? .bitwiseAnd (.number x.toNat) (.number y.toNat) =
        some (.signedWord ((x &&& y).toNat)) := by
      simp [bitwise?, Value.word32?, UInt8.toNat_and]
    rw [signedWord_byte] at bits
    exact ⟨_, .bitwise le re bits, rfl⟩
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Or) rfl w
    have bits : bitwise? .bitwiseOr (.number x.toNat) (.number y.toNat) =
        some (.signedWord ((x ||| y).toNat)) := by
      simp [bitwise?, Value.word32?, UInt8.toNat_or]
    rw [signedWord_byte] at bits
    exact ⟨_, .bitwise le re bits, rfl⟩
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Xor) rfl w
    have bits : bitwise? .bitwiseExclusiveOr (.number x.toNat) (.number y.toNat) =
        some (.signedWord ((x ^^^ y).toNat)) := by
      simp [bitwise?, Value.word32?, UInt8.toNat_xor]
    rw [signedWord_byte] at bits
    exact ⟨_, .bitwise le re bits, rfl⟩
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32And) rfl w
    have bits : bitwise? .bitwiseAnd (.number x.toNat) (.number y.toNat) =
        some (.signedWord ((x &&& y).toNat)) := by
      simp [bitwise?, Value.word32?, Nat.mod_eq_of_lt x.toNat_lt,
        Nat.mod_eq_of_lt y.toNat_lt, UInt32.toNat_and]
    have residue := Value.word32?_signedWord (x &&& y).toNat
    rw [Nat.mod_eq_of_lt (x &&& y).toNat_lt] at residue
    exact ⟨_, unsigned_of_word host (.bitwise le re bits) residue, rfl⟩
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Or) rfl w
    have bits : bitwise? .bitwiseOr (.number x.toNat) (.number y.toNat) =
        some (.signedWord ((x ||| y).toNat)) := by
      simp [bitwise?, Value.word32?, Nat.mod_eq_of_lt x.toNat_lt,
        Nat.mod_eq_of_lt y.toNat_lt, UInt32.toNat_or]
    have residue := Value.word32?_signedWord (x ||| y).toNat
    rw [Nat.mod_eq_of_lt (x ||| y).toNat_lt] at residue
    exact ⟨_, unsigned_of_word host (.bitwise le re bits) residue, rfl⟩
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Xor) rfl w
    have bits : bitwise? .bitwiseExclusiveOr (.number x.toNat) (.number y.toNat) =
        some (.signedWord ((x ^^^ y).toNat)) := by
      simp [bitwise?, Value.word32?, Nat.mod_eq_of_lt x.toNat_lt,
        Nat.mod_eq_of_lt y.toNat_lt, UInt32.toNat_xor]
    have residue := Value.word32?_signedWord (x ^^^ y).toNat
    rw [Nat.mod_eq_of_lt (x ^^^ y).toNat_lt] at residue
    exact ⟨_, unsigned_of_word host (.bitwise le re bits) residue, rfl⟩
  · rintro _ (n : Nat) ⟨_, e, rfl, _⟩ _ w
    cases writes_eq (primitive := .uint8OfNatural) rfl w
    exact ⟨_, byte_of_number host e, rfl⟩
  · rintro _ (x : UInt32) ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ToUInt8) rfl w
    exact ⟨_, byte_of_number host e, rfl⟩
  · rintro _ (n : Nat) ⟨_, e, rfl, _⟩ _ w
    cases writes_eq (primitive := .uint32OfNatural) rfl w
    exact ⟨_, unsigned_of_word host e rfl, rfl⟩
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Add) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have arithmetic := Evaluates.arithmetic (operator := .add) le re rfl
      (show x.toNat < 2 ^ 53 by omega) (show y.toNat < 2 ^ 53 by omega)
      (show x.toNat + y.toNat < 2 ^ 53 by omega)
    refine ⟨_, byte_of_number host arithmetic, ?_⟩
    change Value.number _ = .number ((x + y).toNat)
    simp [UInt8.toNat_add]
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Mul) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have arithmetic := Evaluates.arithmetic (operator := .multiply) le re rfl
      (show x.toNat < 2 ^ 53 by omega) (show y.toNat < 2 ^ 53 by omega)
      (show x.toNat * y.toNat < 2 ^ 53 from lt_trans
        (Nat.mul_lt_mul_of_lt_of_le xl (Nat.le_of_lt yl) (by decide)) (by decide))
    refine ⟨_, byte_of_number host arithmetic, ?_⟩
    change Value.number _ = .number ((x * y).toNat)
    simp [UInt8.toNat_mul]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Add) rfl w
    have xl := x.toNat_lt; have yl := y.toNat_lt
    have arithmetic := Evaluates.arithmetic (operator := .add) le re rfl
      (show x.toNat < 2 ^ 53 by omega) (show y.toNat < 2 ^ 53 by omega)
      (show x.toNat + y.toNat < 2 ^ 53 by omega)
    refine ⟨_, unsigned_of_word host arithmetic rfl, ?_⟩
    change Value.number _ = .number ((x + y).toNat)
    simp [UInt32.toNat_add]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ShiftRight) rfl w
    refine ⟨_, .bitwise le re ?_, rfl⟩
    change bitwise? _ _ _ = some (.number ((x >>> y).toNat))
    simp [bitwise?, Value.word32?, UInt32.toNat_shiftRight,
      Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt]

/-- A sequence of uniquely represented elements is the pointwise image of the represented list. -/
private theorem eq_map_of_forall₂ {α : Type} (encode : α → Value) :
    ∀ {vs xs}, List.Forall₂ (fun v x ↦ v = encode x) vs xs → vs = xs.map encode
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons rfl rest => congrArg (_ :: ·) (eq_map_of_forall₂ encode rest)

/-- The four constructors of finite typed arrays copy exactly their argument elements. -/
private theorem assumption_of_buffer {primitive : Primitive}
    (member : primitive ∈ Effect.bufferOperations) :
    Assumption host representation primitive := by
  simp only [Effect.bufferOperations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    intro inferred type _ _ h environment
    cases inferred <;> cases type <;> cases h
  · rintro _ w
    cases writes_eq (primitive := .byteArrayEmpty) rfl w
    exact ⟨_, .method .symbol rfl .nil (.intrinsic .uint8ArrayOf), rfl,
      by change 0 < 2 ^ 32; decide⟩
  · rintro _ (xs : List UInt8) ⟨_, e, vs, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .byteArrayOfArray) rfl w
    obtain rfl := eq_map_of_forall₂ (fun x : UInt8 ↦ Value.number x.toNat) all
    have len : xs.length < 2 ^ 32 := by simpa using bound
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic (.uint8ArrayFrom len)),
      rfl, by change xs.toArray.size < 2 ^ 32; simpa using len⟩
  · rintro _ w
    cases writes_eq (primitive := .floatArrayEmpty) rfl w
    exact ⟨_, .method .symbol rfl .nil (.intrinsic .float64ArrayOf), rfl,
      by change 0 < 2 ^ 32; decide⟩
  · rintro _ (xs : List Float) ⟨_, e, vs, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .floatArrayOfArray) rfl w
    obtain rfl := eq_map_of_forall₂ Value.binary64 all
    have len : xs.length < 2 ^ 32 := by simpa using bound
    exact ⟨_, .method .symbol rfl (.cons e .nil) (.intrinsic (.float64ArrayFrom len)),
      rfl, by change xs.toArray.size < 2 ^ 32; simpa using len⟩

/-- The signed operations preserve the safe-integer bound, as does the remainder of two words. -/
private theorem assumption_of_exactInteger {primitive : Primitive}
    (member : primitive ∈ Effect.exactIntegerOperations) :
    Assumption host representation primitive := by
  simp only [Effect.exactIntegerOperations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro inferred type _ _ h environment
    cases inferred <;> cases type <;> cases h
  · rintro _ (x : Int) ⟨_, e, rfl, bound⟩ _ w
    cases writes_eq (primitive := .integerNegate) rfl w
    have negated : (0 - x).natAbs < 2 ^ 53 := by simpa using bound
    refine ⟨_, .integerSubtract (x := 0) .literal e (by decide) bound negated, ?_, ?_⟩
    · change Value.ofInt (0 - x) = .ofInt (-x)
      rw [zero_sub]
    · change (-x).natAbs < 2 ^ 53
      simpa using bound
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
    rcases le_total x y with h | h
    · simpa only [min_eq_left h] using xb
    · simpa only [min_eq_right h] using yb
  · rintro _ (x : Int) ⟨_, le, rfl, xb⟩ _ (y : Int) ⟨_, re, rfl, yb⟩ _ w
    cases writes_eq (primitive := .integerMax) rfl w
    refine ⟨_, .method .symbol rfl (.cons le (.cons re .nil))
      (.intrinsic (.integerMax xb yb)), rfl, ?_⟩
    change (max x y).natAbs < 2 ^ 53
    rcases le_total x y with h | h
    · simpa only [max_eq_right h] using yb
    · simpa only [max_eq_left h] using xb
  · rintro _ (x : UInt8) ⟨_, le, rfl⟩ _ (y : UInt8) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint8Mod) rfl w
    have xb := x.toNat_lt; have yb := y.toNat_lt
    by_cases zero : y.toNat = 0
    · refine ⟨_, .conditionalTrue (.compare re .literal
        (by simp [Value.ofLiteral, compare?, strictlyEqual?, zero])) le, ?_⟩
      change Value.number x.toNat = .number ((x % y).toNat)
      simp [UInt8.toNat_mod, zero]
    · have rem := Evaluates.arithmetic (operator := .remainder) le re
        (by simp [arithmetic?, zero]) (by omega) (by omega)
        (lt_of_le_of_lt (Nat.mod_le x.toNat y.toNat) (show x.toNat < 2 ^ 53 by omega))
      refine ⟨_, .conditionalFalse (.compare re .literal
        (by simp [Value.ofLiteral, compare?, strictlyEqual?, zero])) rem, ?_⟩
      change Value.number _ = .number ((x % y).toNat)
      rw [UInt8.toNat_mod]
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Mod) rfl w
    have xb := x.toNat_lt; have yb := y.toNat_lt
    by_cases zero : y.toNat = 0
    · refine ⟨_, .conditionalTrue (.compare re .literal
        (by simp [Value.ofLiteral, compare?, strictlyEqual?, zero])) le, ?_⟩
      change Value.number x.toNat = .number ((x % y).toNat)
      simp [UInt32.toNat_mod, zero]
    · have rem := Evaluates.arithmetic (operator := .remainder) le re
        (by simp [arithmetic?, zero]) (by omega) (by omega)
        (lt_of_le_of_lt (Nat.mod_le x.toNat y.toNat) (show x.toNat < 2 ^ 53 by omega))
      refine ⟨_, .conditionalFalse (.compare re .literal
        (by simp [Value.ofLiteral, compare?, strictlyEqual?, zero])) rem, ?_⟩
      change Value.number _ = .number ((x % y).toNat)
      rw [UInt32.toNat_mod]

/-- The remaining projected word operations and the lengths and indexed reads of buffers. -/
private theorem assumption_of_indexed {primitive : Primitive}
    (member : primitive ∈ Effect.indexedOperations) : Assumption host representation primitive := by
  simp only [Effect.indexedOperations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro i t _ _ h _; rcases i with _ | ⟨item, _ | _⟩ <;> cases t <;> cases h
    rintro _ (xs : List (item.Denotation interpretation.types)) ⟨_, e, vs, rfl, bound, all⟩ _ w
    cases writes_eq (primitive := .arraySize) rfl w
    have size : xs.toArray.size = xs.length := List.size_toArray
    refine ⟨_, .member e rfl, ?_, ?_⟩
    · exact congrArg Value.number (all.length_eq.trans size.symm)
    · change xs.toArray.size < 2 ^ 53
      rw [size, ← all.length_eq]
      exact lt_trans bound (by decide)
  all_goals
    intro inferred type _ _ h environment
    cases inferred <;> cases type <;> cases h
  · rintro _ (buffer : ByteArray) ⟨_, ea, rfl, _⟩ _ (i : Nat) ⟨_, ei, rfl, _⟩ _ w
    cases writes_eq (primitive := .byteArrayGet) rfl w
    obtain ⟨xs⟩ := buffer
    change ∃ v, _ ∧ v = Value.number (xs[i]!.toNat)
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    cases h : xs[i]? with
    | none =>
      exact ⟨_, .coalesceUndefined (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) .literal, rfl⟩
    | some x =>
      exact ⟨_, .coalesceNumber (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) rfl, rfl⟩
  · rintro _ (buffer : FloatArray) ⟨_, ea, rfl, _⟩ _ (i : Nat) ⟨_, ei, rfl, _⟩ _ w
    cases writes_eq (primitive := .floatArrayGet) rfl w
    obtain ⟨xs⟩ := buffer
    change ∃ v, _ ∧ v = Value.binary64 (xs[i]!)
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    cases h : xs[i]? with
    | none =>
      exact ⟨_, .coalesceUndefined (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) .floatZero, rfl⟩
    | some x =>
      exact ⟨_, .coalesceNumber (.bufferElement ea ei
        (by simp [Value.bufferElement?, h])) rfl, rfl⟩
  · rintro _ (x : UInt32) ⟨_, e, rfl⟩ _ w
    cases writes_eq (primitive := .uint32Complement) rfl w
    have word : (Value.number x.toNat).word32? = some x.toNat :=
      congrArg some (Nat.mod_eq_of_lt x.toNat_lt)
    have complement := Evaluates.complement e word
    have residue := Value.word32?_signedWord (~~~x).toNat
    rw [Nat.mod_eq_of_lt (~~~x).toNat_lt] at residue
    have wneg : (~~~x).toNat = 2 ^ 32 - 1 - x.toNat := UInt32.toNat_not x
    rw [wneg] at residue
    refine ⟨_, unsigned_of_word host complement residue, ?_⟩
    exact congrArg Value.number wneg.symm
  · rintro _ (x : UInt32) ⟨_, le, rfl⟩ _ (y : UInt32) ⟨_, re, rfl⟩ _ w
    cases writes_eq (primitive := .uint32ShiftLeft) rfl w
    have shift := Evaluates.bitwise (operator := .shiftLeft)
      (z := Value.signedWord (x.toNat <<< (y.toNat % 32))) le re (by
      simp [bitwise?, Value.word32?, Nat.mod_eq_of_lt x.toNat_lt,
        Nat.mod_eq_of_lt y.toNat_lt])
    refine ⟨_, unsigned_of_word host shift (Value.word32?_signedWord _), ?_⟩
    change Value.number _ = .number ((x <<< y).toNat)
    rw [UInt32.toNat_shiftLeft]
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
    have mask : bitwise? .bitwiseAnd (.number y.toNat) (.number 7) =
        some (.number (y.toNat % 8)) := by
      have h := y.toNat_lt
      change some (Value.signedWord ((y.toNat % 2 ^ 32) &&& 7)) = _
      rw [Nat.mod_eq_of_lt (show y.toNat < 2 ^ 32 by omega),
        show 7 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      simp only [Value.signedWord, Nat.mod_eq_of_lt (show y.toNat % 8 < 2 ^ 32 by omega)]
      split <;> first | rfl | omega
    refine ⟨_, .bitwise le (.bitwise re .literal mask) ?_, rfl⟩
    change bitwise? _ _ _ = some (.number (x >>> y).toNat)
    have small : y.toNat % 8 % 32 = y.toNat % 8 := Nat.mod_eq_of_lt (by omega)
    simp [bitwise?, Value.word32?, UInt8.toNat_shiftRight, small]

/-- The primitives discharged by the certificate. -/
def provedPrimitives : List Primitive := Effect.provedPrimitives

/-- Every primitive in {name}`provedPrimitives` satisfies its assumption in the JavaScript model. -/
theorem assumption_of_proved {primitive : Primitive} (h : primitive ∈ provedPrimitives) :
    Assumption host representation primitive := by
  rcases List.mem_append.mp h with previous | indexed
  · rcases List.mem_append.mp previous with old | integer
    · rcases List.mem_append.mp old with previous | buffer
      · rcases List.mem_append.mp previous with numeric | word
        · rcases List.mem_append.mp numeric with previous | operation
          · rcases List.mem_append.mp previous with data | comparison
            · exact assumption_of_data host representation data
            · exact assumption_of_numericComparison host representation comparison
          · exact assumption_of_numericOperation host representation operation
        · exact assumption_of_word host representation word
      · exact assumption_of_buffer host representation buffer
    · exact assumption_of_exactInteger host representation integer
  · exact assumption_of_indexed host representation indexed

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
