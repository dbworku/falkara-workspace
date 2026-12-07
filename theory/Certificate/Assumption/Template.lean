/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Representation

import all Binding.Effect.Rules
import all TypeScript.Template

/-!
# Template

The module proves what the rules of Effect write and how the calls of the built-in objects of
JavaScript that their templates make evaluate: the expression that a rule writes is the template
instantiated at the arguments, the boolean and comparing operators and the binary methods of
{lit}`globalThis.Math` meet their assumptions, and a callback that represents a function, called by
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
  intro _ x ⟨_, le, lr⟩ _ y ⟨_, re, rr⟩ _ w
  obtain rfl := lr; obtain rfl := rr
  exact ⟨_, eval x y le re _ w, rfl⟩

/-- The rule of conditional choice writes the condition of its arguments. -/
theorem writes_booleanCond {condition whenTrue whenFalse : TypeScript.Expression} :
    Writes .booleanCond [condition, whenTrue, whenFalse]
      (.conditional condition whenTrue whenFalse) :=
  ⟨_, _, rfl, rfl⟩

/-- The rule of conditional choice writes {lit}`? :`, so its assumption holds in the model. -/
theorem assumption_booleanCond : Assumption host representation .booleanCond := by
  intro i _ _ _ h _; cases i <;> cases h
  intro _ c ⟨_, ce, cr⟩ _ _ ⟨_, te, tr⟩ _ _ ⟨_, fe, fr⟩ _ w
  cases writes_eq (primitive := .booleanCond) rfl w; obtain rfl := cr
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

/-- A binary {lit}`globalThis.Math` primitive on natural numbers below $`2^{53}` satisfies its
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
      Every Calls host callback whole index values (xs.all p)
  | _, [], [], .nil => .nil
  | index, value :: _, x :: _, .cons represents rest => by
    cases holds : p x
    · simpa [holds] using
        Every.stop (rest := _) (holds ▸ called value x represents [.number index, whole])
    · simpa [holds] using
        Every.next (holds ▸ called value x represents [.number index, whole])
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
      ∃ results, Maps Calls host callback whole index values results ∧
        results.length = values.length ∧
        List.Forall₂ (Represents host representation codomain) results (xs.map f)
  | _, [], [], .nil => ⟨[], .nil, rfl, .nil⟩
  | index, value :: _, x :: _, .cons represents rest => by
    obtain ⟨result, call, resultRepresents⟩ := called value x represents [.number index, whole]
    obtain ⟨results, maps, length, all⟩ := maps_of_forall₂ called rest
    exact ⟨result :: results, .cons call maps, by simp [length], .cons resultRepresents all⟩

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
    (compared : ∀ value y, represents value y → strictlyEqual? target value = some (x == y)) :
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
      ∃ result, Reduces Calls host callback whole index initial values result ∧
        Represents host representation accumulator result (xs.foldl f y)
  | _, _, _, [], [], represented, .nil => ⟨_, .nil, represented⟩
  | index, initial, y, value :: _, x :: _, represented, .cons elementRepresents rest => by
    obtain ⟨next, call, nextRepresents⟩ :=
      called initial y represented value x elementRepresents [.number index, whole]
    obtain ⟨result, reduces, resultRepresents⟩ := reduces_of_forall₂ called nextRepresents rest
    exact ⟨result, .cons call reduces, resultRepresents⟩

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
  constructor
  · split <;> (rw [show codeUnitsOf "a" = [97] from rfl, List.cons_le_cons_iff]; simp; omega)
  · intro _
    split <;> (rw [show codeUnitsOf "z" = [122] from rfl, List.cons_le_cons_iff]; simp; omega)

/-- A callback that negates a predicate failing somewhere on a list finds the length of the prefix
of the elements of which the predicate holds, and the elements that represent the list up to that
index represent the prefix. -/
theorem findsIndex_of_forall₂ {item : SemanticType} {callback whole : Value}
    {p : item.Denotation interpretation.types → Bool}
    (called : ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (!p x))) :
    ∀ {index : ℕ} {values : List Value} {xs : List (item.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation item) values xs → xs.all p = false →
      ∃ found, FindsIndex Calls host callback whole index values (index + found) ∧
        List.Forall₂ (Represents host representation item) (values.take found) (xs.takeWhile p)
  | _, _, _, .nil, failed => by simp at failed
  | index, value :: _, x :: _, .cons represents rest, failed => by
    cases holds : p x
    · refine ⟨0, ?_, by simp [holds]⟩
      simpa using FindsIndex.found (rest := _)
        (by simpa [holds] using called value x represents [.number index, whole])
    · obtain ⟨found, foundRest, prefixRepresents⟩ :=
        findsIndex_of_forall₂ (index := index + 1) (whole := whole) called rest
          (by simpa [holds] using failed)
      exact ⟨found + 1, .next
        (by simpa [holds] using called value x represents [.number index, whole])
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using foundRest),
        by simpa [holds] using List.Forall₂.cons represents prefixRepresents⟩

/-- The prefix of a list of whose elements a predicate holds throughout is the list. -/
theorem takeWhile_of_all {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = true → xs.takeWhile p = xs
  | [], _ => rfl
  | _ :: _, holds => by
    simp only [List.all_cons, Bool.and_eq_true] at holds
    simp [List.takeWhile, holds.1, takeWhile_of_all holds.2]

end Translator.Certificate
