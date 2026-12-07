/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption -- shake: keep
public import Certificate.Lowering.Application
public import Certificate.Lowering.Argument -- shake: keep
public import Certificate.Lowering.Binder -- shake: keep
public import Certificate.Lowering.Body -- shake: keep
public import Certificate.Lowering.Data -- shake: keep
public import Certificate.Lowering.Fragment -- shake: keep
public import Certificate.Lowering.Function -- shake: keep
public import Certificate.Lowering.Scope -- shake: keep
public import Certificate.Lowering.Sound -- shake: keep

import Batteries.Tactic.SeqFocus

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Lowering

The module proves that the lowering of a term of the core into an expression of TypeScript keeps its
meaning: wherever a term of the covered fragment means a value of Lean at a semantic type and the
lowering gives it an expression, the expression evaluates, in an environment that represents the
variables of the term, to a value that represents the meaning of the term, given the model of
JavaScript, the assumption of the rule of every primitive that the term applies, and the
representation of the declarations of the theory that the term names. It proves as well that the
component that the simplification of the core selects of a whole built from its components, a field
of a structure or of a pair that names its fields or an element of a tuple, means what the
projection means, so that its lowering keeps that meaning.

## Implementation Notes

Of the rewrites of the simplification, the module proves the selection of a component in general,
where every structure of the interpretation gives back the values of the fields of the structure it
builds, as Lean does by the eta rule of structures. The meaning of a term reads the type of each
subterm, and a rewrite may lose the type of a subterm, as of a function whose binders name none. A
rewrite inside a term and every other rewrite rest therefore on the certificate of every
declaration, which the kernel of Lean checks on the simplified body: the function applied at once,
the copy of a value, the binding that no term reads, the binding of projections, the choice between
one term twice, the projection that crosses a choice, and the inlined call of a function of the
theory, whose meaning is the value that the interpretation gives the function rather than its term.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

mutual

/-- The body that the lowering without readers gives a covered term keeps the meaning of the term,
in the place of the body of a function and of an expression alike. -/
theorem sound_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ term, SoundAt host representation lowering term
  | .bound name => fun _ _ _ lowered ↦ by
    simp only [Effect.lowerBody, readers, List.lookup, Option.getD, pure, Except.pure,
      Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ _ _ _ represented _ type meaning denoted
    obtain ⟨⟨found, get⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨bound, boundLooked, represents⟩ :=
      represented name found get (by simp [Term.mentions]) looked
    refine ⟨bound, .identifier boundLooked, ?_⟩
    dsimp only at denoted
    split at denoted
    · rename_i same; subst same; cases denoted; exact represents
    split at denoted <;> [skip; cases denoted]
    split at denoted <;> [skip; cases denoted]
    rename_i domain _ _ _ same; subst same; cases denoted
    cases domain with
    | unit =>
      exact ⟨fun argument x ar this extra _ ↦ represents.1 this argument x extra ar, represents.2⟩
    | _ =>
      intro argument x argumentRepresents this extra _
      exact represents this argument x extra argumentRepresents
  | .number _ | .text _ | .character _ | .unit => fun _ _ covered lowered ↦ by
    simp only [Term.covered, decide_eq_true_eq] at covered
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ type meaning denoted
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
  intro same
  simp only [Term.captureFree, List.all_eq_true] at free
  have excluded := free bound inside
  rw [same, List.contains_iff_mem.mpr read] at excluded
  exact absurd excluded (by decide)

/-- The globals, structures, and bundles of a term represented in an environment. -/
def TermEnvironment (lowering : Effect.TermContext) (term : Term) (env : Environment) : Prop :=
  (∀ g ∈ term.globals, Global host representation lowering env g) ∧
  (∀ r x, interpretation.structure? r = some x → Structure host representation lowering env r x) ∧
  (∀ b ∈ interpretation.bundles, Bundle host lowering env b.1 b.2)

/-- Extending and masking an environment with names a term does not read preserves its
{name}`TermEnvironment`. -/
theorem extend_environment {lowering : Effect.TermContext} {term : Term}
    {environment scope : Environment} {blocked : List String}
    (absent : ∀ entry ∈ scope, entry.1 ∉ term.readNames interpretation lowering.module)
    (unmasked : ∀ b ∈ blocked, b ∉ term.readNames interpretation lowering.module)
    (env : TermEnvironment host representation lowering term environment) :
    TermEnvironment host representation lowering term (scope ++ mask blocked environment) := by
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
    term.primitives
    term.globals term.boundNames environment (List.Subset.refl _) (List.Subset.refl _)
    (List.Subset.refl _)
    ⟨assumed, fun g mg s b i hb ↦ (ext s b i hb).1 g mg,
      fun r x fx s b i hb ↦ (ext s b i hb).2.1 r x fx,
      fun r mr s b i hb ↦ (ext s b i hb).2.2 r mr⟩
    context values (representsContextOn_mono host representation used represented) own type meaning
    denoted)

end Translator.Certificate
