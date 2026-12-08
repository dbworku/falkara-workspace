/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption -- shake: keep
public import Certificate.Lowering.Body
public import Certificate.Lowering.Sound

import Semantics.Term.Equation
import all Core.Term.Simplification
import all Core.Term
import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Application
import Certificate.Lowering.Function

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Lowering

The module proves that the lowering of a term of the core into an expression of TypeScript keeps its
meaning: wherever a term of the covered fragment means a value of Lean at a semantic type and the
lowering gives it an expression, the expression evaluates, in an environment that represents the
variables of the term, to a value that represents the meaning of the term, given the model of
JavaScript, the assumption of the rule of every primitive that the term applies, and the
representation of the declarations of the theory that the term names.

## Implementation Notes

The meaning of a term reads the type of each subterm, and a rewrite of the simplification may lose
the type of a subterm, as of a function whose binders name none. Every rewrite of the
simplification therefore rests on the certificate of each declaration, which the kernel of Lean
checks on the simplified body: the function applied at once, the copy of a value, the binding that
no term reads, the choice between one term twice, the projection of a whole of known components,
and the inlined call of a function of the theory, whose meaning is the value that the
interpretation gives the function rather than its term.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- One simplification step on a conditional with equal branches preserves its denotation
when the test denotes a boolean. -/
theorem denote_simplify_booleanCond (i : Interpretation) (c : Context) (test branch : Term)
    (type : SemanticType) (rules : Simplification) {predicate}
    (known : test.denote i c .boolean = some predicate) :
    let choice := Term.primitive .booleanCond [test, branch, branch]
    (choice.simplify rules 1).denote i c type = choice.denote i c type := by
  let choice := Term.primitive .booleanCond [test, branch, branch]
  change (((if branch == branch then some branch else none : Option Term).map
    (Term.simplify rules 0)).getD choice).denote i c type = choice.denote i c type
  cases branch == branch with
  | false => rfl
  | true => exact (Term.denote_booleanCond_same i c test branch type known).symm

mutual

/-- The body that the lowering without readers gives a covered term keeps the meaning of the term,
in the place of the body of a function and of an expression alike. -/
theorem sound_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ term, SoundAt host representation lowering term
  | .bound name => fun _ _ _ lowered ↦ by
    simp only [Effect.lowerBody, readers, List.lookup, Option.getD, pure, Except.pure,
      Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ represented _ type meaning denoted
    obtain ⟨⟨found, get⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨bound, boundLooked, represents⟩ :=
      represented name found get (by simp [Term.mentions]) looked
    refine ⟨bound, .identifier boundLooked, ?_⟩
    dsimp only at denoted
    split at denoted
    · rename_i same; subst same; cases denoted; exact represents
    split at denoted <;> [skip; cases denoted]
    split at denoted <;> [skip; cases denoted]
    rename_i domain _ _ _ same
    subst same
    cases denoted
    cases domain with
    | unit =>
      exact ⟨fun argument x ar this extra _ ↦ represents.1 this argument x extra ar, represents.2⟩
    | _ => exact fun argument x argumentRepresents this extra _ ↦
      represents this argument x extra argumentRepresents
  | .number _ | .text _ | .character _ | .unit => fun _ _ covered lowered ↦ by
    simp only [Term.covered, decide_eq_true_eq] at covered
    simp only [Effect.lowerBody, Effect.safeIntegerOf, covered] at lowered
    cases lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ type meaning denoted
    cases type <;> cases denoted
    first | exact ⟨_, .literal, rfl, covered⟩ | exact ⟨_, .literal, rfl⟩
  | .array elements => soundAt_array host representation (soundAll_of_lowerBody readers elements)
  | .element tuple _ => soundAt_element host representation (sound_of_lowerBody readers tuple)
  | .field whole _ => soundAt_field host representation (sound_of_lowerBody readers whole)
  | .pair _ first second => soundAt_pair host representation (sound_of_lowerBody readers first)
    (sound_of_lowerBody readers second)
  | .applyMorphism arrow argument => soundAt_applyMorphism host representation
    (sound_of_lowerBody readers arrow) (sound_of_lowerBody readers argument)
  | .morphism function => soundAt_morphism host representation (sound_of_lowerBody readers function)
  | .lambda _ term _ => soundAt_lambda host representation readers (sound_of_lowerBody readers term)
  | .bind _ value term => soundAt_bind host representation readers
    (sound_of_lowerBody readers value) (sound_of_lowerBody readers term)
  | .construct _ _ fields => soundAt_construct host representation
    (soundFields_of_lowerBody readers fields)
  | .global _ terms => soundAt_global host representation (soundAll_of_lowerBody readers terms)
  | .call function arguments => soundAt_call host representation
    (sound_of_lowerBody readers function) (soundAll_of_lowerBody readers arguments)
  | .primitive _ terms =>
    soundAt_primitive host representation (soundAll_of_lowerBody readers terms)
  | .sample _ | .natural _ | .numeral .. | .functorMap _ _ => fun _ _ covered ↦ by
    simp [Term.covered] at covered

/-- The lowering without readers keeps the meaning of every covered term of a list. -/
theorem soundAll_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ terms : List Term, ∀ term ∈ terms, SoundAt host representation lowering term
  | [] => nofun
  | term :: rest => List.forall_mem_cons.mpr
    ⟨sound_of_lowerBody readers term, soundAll_of_lowerBody readers rest⟩

/-- The lowering without readers keeps the meaning of the covered value of every field of a list. -/
theorem soundFields_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ fields : List (String × Term), ∀ field ∈ fields, SoundAt host representation lowering field.2
  | [] => nofun
  | (_, term) :: rest => List.forall_mem_cons.mpr
    ⟨sound_of_lowerBody readers term, soundFields_of_lowerBody readers rest⟩

end

include host representation in
/-- Every constant that the statements of the body that the lowering without readers gives a term
covered in the place of the body of a function declare is a name that the term binds, absent from
every scope in which the binders of the term bind names of their own. -/
theorem declaredNames_of_lowerBody {lowering : Effect.TermContext}
    (readers : lowering.readers = []) {term : Term} (covered : term.covered true)
    {body : TypeScript.Body} (lowered : Effect.lowerBody lowering term = .ok body) :
    ∀ name ∈ declaredNames (Effect.statementsOf body), name ∈ term.boundNames ∧
      ∀ scope, Effect.ownNames scope term → name ∉ scope :=
  (sound_of_lowerBody host representation readers term true body covered lowered).2.1

/-- A name that a file imports, or a name absent from both an extension scope and a dead-zone mask,
evaluates in the extended and masked environment to the value it evaluates to in the original
environment. -/
theorem evaluates_append_mask {scope environment : Environment} {blocked : List String}
    {expression : TypeScript.Expression} {value : Value}
    (reads : (∃ symbol, expression = .symbol symbol) ∨
      ∃ name, expression = .identifier name ∧
        (∀ entry ∈ scope, entry.1 ≠ name) ∧ name ∉ blocked)
    (evaluated : Evaluates host environment expression value) :
    Evaluates host (scope ++ mask blocked environment) expression value := by
  rcases reads with ⟨_, rfl⟩ | ⟨_, rfl, absent, unmasked⟩
  · cases evaluated; exact .symbol
  · cases evaluated with
    | identifier looked =>
      exact .identifier ((lookup_append_of_absent absent).trans
        ((lookup_mask_of_absent unmasked).trans looked))

/-- A term free of capture in a module binds no name that the expression of a declaration of the
module among those that it names, or the constructor of a structure or of a bundled structure of the
interpretation, may read in the module. -/
theorem absent_of_captureFree {module : Option Lean.Name} {term : Term}
    (free : term.captureFree interpretation module) {name : String}
    (read : name ∈ term.readNames interpretation module) {bound : String}
    (inside : bound ∈ term.boundNames) : bound ≠ name := by
  rintro rfl
  simp_all [Term.captureFree]

/-- Extending and masking an environment with names that a term does not read keeps the
representation of its declarations. -/
theorem extend_environment {lowering : Effect.TermContext} {term : Term}
    {environment scope : Environment} {blocked : List String}
    (absent : ∀ entry ∈ scope, entry.1 ∉ term.readNames interpretation lowering.module)
    (unmasked : ∀ b ∈ blocked, b ∉ term.readNames interpretation lowering.module)
    (env : Declarations host representation lowering term.globals environment) :
    Declarations host representation lowering term.globals (scope ++ mask blocked environment) := by
  have lift : ∀ {e v}, ((∃ s, e = .symbol s) ∨
      ∃ n ∈ term.readNames interpretation lowering.module, e = .identifier n) →
      Evaluates host environment e v → Evaluates host (scope ++ mask blocked environment) e v :=
    fun shape ↦ evaluates_append_mask host (shape.imp id fun ⟨n, r, eq⟩ ↦
      ⟨n, eq, fun _ m h ↦ absent _ m (h ▸ r), fun h ↦ unmasked _ h r⟩)
  have cReads : ∀ ref ∈ interpretation.structures.map (·.1) ++ interpretation.bundles.map (·.1),
      ∀ {c},
      Effect.lowerBody lowering (.construct ref none []) =
        .ok (.expression (.call c [.object []])) →
      (∃ s, c = .symbol s) ∨
        ∃ n ∈ term.readNames interpretation lowering.module, c = .identifier n :=
    fun ref dec _ h ↦ (reads_of_lowerBody_construct h).imp id fun ⟨n, r, im, eq⟩ ↦
      ⟨n, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨ref, List.mem_filter.mpr ⟨dec, im⟩, r⟩), eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨ref, _⟩ m gt v expr lk h
    obtain ⟨fn, ev, rep⟩ := env.1 _ m gt v expr lk h
    exact ⟨fn, lift ((reads_of_lowerBody_global h).imp id fun ⟨n, r, im, eq⟩ ↦
      ⟨n, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ref,
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, m, rfl⟩, im⟩, r⟩), eq⟩) ev, rep⟩
  · intro ref interp found
    obtain ⟨fields, constructed⟩ := env.2.1 ref interp found
    refine ⟨fields, fun c h ↦ ?_⟩
    obtain ⟨fn, ev, calls⟩ := constructed c h
    obtain ⟨e, m, ef⟩ := List.exists_of_findSome?_eq_some found
    split at ef <;> [rename_i same; cases ef]
    exact ⟨fn, lift (cReads ref
      (List.mem_append_left _ (List.mem_map.mpr ⟨e, m, same⟩)) h) ev, calls⟩
  · intro bundle m c h
    obtain ⟨fn, ev, calls⟩ := env.2.2 bundle m c h
    exact ⟨fn, lift (cReads bundle.1
      (List.mem_append_right _ (List.mem_map.mpr ⟨bundle, m, rfl⟩)) h) ev, calls⟩

/-- The lowering keeps the meaning of a term: where the lowering without readers gives a term
covered in the place of the body of a function, free of capture, and with binders of their own names
a body, and the term means a value at a semantic type in a context whose variables mentioned by the
term an environment represents, the body gives in the environment a value that represents the
meaning, given
the model of JavaScript, the assumption of the rule of every primitive that the term applies, the
representation in the environment of every declaration of the theory that the term names, at the
number of arguments it gives it, of every structure of the theory, and of every bundled structure.
-/
theorem computes_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {term : Term} (covered : term.covered true)
    (free : term.captureFree interpretation lowering.module)
    {body : TypeScript.Body} (lowered : Effect.lowerBody lowering term = .ok body)
    {environment : Environment}
    (assumed : ∀ primitive ∈ term.primitives, Assumption host representation primitive)
    (named : ∀ global ∈ term.globals, Global host representation lowering environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation lowering environment reference interpreted)
    (bundled : ∀ bundle ∈ interpretation.bundles,
      Bundle host lowering environment bundle.1 bundle.2)
    {context : Context} {values : context.Denotation interpretation.types}
    {needed : String → Prop}
    (represented : RepresentsContextOn host representation needed environment context values)
    (own : Effect.ownNames (context.map (·.1)) term)
    {type : SemanticType} {meaning : context.Denotation interpretation.types →
      type.Denotation interpretation.types}
    (denoted : Term.denote interpretation context term type = some meaning)
    (used : ∀ name, term.mentions name = true → needed name := by intro _ _; trivial) :
    ∃ value, EvaluatesBody host environment body value ∧
      Represents host representation type value (meaning values) :=
  have ext := fun scope blocked inside hb ↦
    extend_environment host representation (scope := scope) (blocked := blocked)
      (fun e m r ↦ absent_of_captureFree free r (inside e m) rfl)
      (fun b mb r ↦ absent_of_captureFree free r (hb b mb) rfl)
      ⟨named, structured, bundled⟩
  Exists.imp (fun _ computed ↦ ⟨evaluatesBody_of_evaluates host computed.1, computed.2⟩)
    ((sound_of_lowerBody host representation readers term true body covered lowered).2.2
      environment ⟨assumed, ext⟩ context values (represented.sub used) own type meaning denoted)

end Translator.Certificate
