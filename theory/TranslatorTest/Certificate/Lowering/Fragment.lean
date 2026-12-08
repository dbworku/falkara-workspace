module

public meta import Lean.Elab.Term
meta import Translator.Fresh
meta import Translator.Target.Effect.Module
meta import TypeScript.Print
meta import Certificate.Lowering
public import Certificate.Implementation

/-!
# Fragment

The module defines the checks of the forms of the fragment that no function of the theory takes, on
terms of their own: the call without arguments of a declaration that takes type parameters alone, by
the theorem at an interpretation of one such declaration, the refusal of a function and a binding of
the name {lit}`undefined`, the one value of the type of one value, and a term that captures the name
of a declaration of its module and does not in another.

## Implementation Notes

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

open Translator

@[expose] public section

/-- The declaration that {lit}`calledInterpretation` interprets, as a module {lit}`Called` declares
it. -/
def calledReference : Core.Reference :=
  { declaration := `Called.called, module := `Called, words := ["called"] }

/-- An interpretation of one declaration of the theory, the natural number 3, which takes type
parameters alone and which a term calls with no arguments. -/
def calledInterpretation : Core.Interpretation :=
  { types := { named := fun _ ↦ Unit, parameters := fun _ ↦ Unit, monad := Id },
    monadInstance := inferInstanceAs (Monad Id), structures := [], bundles := [],
    globals := [(calledReference, ⟨.natural, (3 : ℕ)⟩)] }

end

/-- The call without arguments of a declaration that takes type parameters alone lowers to an
expression that represents its value, given its representation as a call without arguments, which
the kernel of Lean checks with the covered fragment, the freedom of capture, and the meaning of the
term by definition. -/
example (host : JavaScript.Host)
    (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = []) (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering (.call (.global calledReference []) []) = .ok body)
    (environment : JavaScript.Environment)
    (named :
      Certificate.Global host representation lowering environment (calledReference, some 0)) :
    ∃ value, JavaScript.EvaluatesBody host environment body value ∧
      Certificate.Represents host representation .natural value (3 : ℕ) :=
  Certificate.computes_of_lowerBody (context := []) (type := .natural)
    (meaning := fun _ ↦ (3 : ℕ)) host representation readers rfl rfl lowered
    (fun _ member ↦ nomatch member)
    (fun global member ↦ by
      simp only [Core.Term.globals, List.mem_singleton] at member
      exact member ▸ named)
    (fun _ _ found ↦ nomatch found) (fun _ member ↦ nomatch member)
    (Certificate.representsContext_nil host representation) rfl rfl

/-- info: [true, true, false, true, true] -/
#guard_msgs in
#eval
  -- A function and a binding of the name `undefined` refuse, as the name is the one value of the
  -- type of one value, which the lowering writes for `Term.unit` and the fragment covers.
  let lowering : Effect.TermContext := { theory := `Called, readers := [] }
  [Effect.lowerBody lowering (.lambda [⟨.name "undefined", none⟩] (.bound "undefined"))
      matches .error .forbiddenBinder,
    Effect.lowerBody lowering (.bind "undefined" (.number 1) .unit) matches .error .forbiddenBinder,
    -- A term that binds the name that a declaration of its module takes there captures it, and
    -- the same term written in another module captures nothing.
    Core.Term.captureFree calledInterpretation (some `Called)
      (.lambda [⟨.name "called", none⟩] (.global calledReference [])),
    Core.Term.captureFree calledInterpretation (some `Other)
      (.lambda [⟨.name "called", none⟩] (.global calledReference [])),
    Core.Term.covered .unit false && Effect.lowerBody lowering .unit matches
      .ok (.expression (.literal .undefined))]

/-- A positional two-argument callback passed to a higher-order positional function lowers to an
expression that keeps its meaning, certified by the kernel of Lean via
{name}`Translator.Certificate.computes_of_lowerBody`. -/
example (host : JavaScript.Host)
    (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = []) (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering
        (.call (.bound "fold")
          [.number 0,
            .lambda [⟨.name "acc", none⟩, ⟨.name "item", none⟩]
              (.primitive .booleanCond
                [.primitive .naturalLessEqual [.bound "acc", .bound "item"],
                  .bound "item", .bound "acc"])]) = .ok body)
    (environment : JavaScript.Environment)
    (fold : ℕ → (ℕ → ℕ → ℕ) → ℕ)
    (represented : Certificate.RepresentsContext host representation environment
      [("fold", .binary .natural (.binary .natural .natural .natural) .natural)]
      (fold, ())) :
    ∃ value, JavaScript.EvaluatesBody host environment body value ∧
      Certificate.Represents host representation .natural value
        (fold 0 fun acc item ↦ cond (decide (acc ≤ item)) item acc) :=
  Certificate.computes_of_lowerBody
    (context := [("fold", .binary .natural (.binary .natural .natural .natural) .natural)])
    (type := .natural)
    (meaning := fun values ↦
      values.1 (0 : ℕ) fun (acc item : ℕ) ↦ cond (decide (acc ≤ item)) item acc)
    host representation readers rfl rfl lowered
    (fun primitive member ↦ by
      simp only [Core.Term.primitives, Core.Term.primitivesAll, List.append_nil, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact Certificate.assumption_of_proved host representation (by decide +kernel)
      · exact Certificate.assumption_of_proved host representation (by decide +kernel))
    (fun _ member ↦ nomatch member)
    (fun _ _ found ↦ nomatch found) (fun _ member ↦ nomatch member)
    represented rfl rfl

/-- A conditional returning positional two-argument functions lowers to an expression that keeps
its meaning at a positional semantic type, certified by the kernel of Lean. -/
example (host : JavaScript.Host)
    (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = []) (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering
        (.primitive .booleanCond
          [.bound "flag",
            .lambda [⟨.name "left", none⟩, ⟨.name "right", none⟩] (.bound "left"),
            .lambda [⟨.name "left", none⟩, ⟨.name "right", none⟩] (.bound "right")]) =
      .ok body)
    (environment : JavaScript.Environment) (flag : Bool)
    (represented : Certificate.RepresentsContext host representation environment
      [("flag", .boolean)] (flag, ())) :
    ∃ value, JavaScript.EvaluatesBody host environment body value ∧
      Certificate.Represents host representation (.binary .natural .natural .natural) value
        (cond flag (fun left _ ↦ left) (fun _ right ↦ right)) :=
  Certificate.computes_of_lowerBody
    (context := [("flag", .boolean)])
    (type := .binary .natural .natural .natural)
    (meaning := fun values ↦ cond values.1 (fun left _ ↦ left) (fun _ right ↦ right))
    host representation readers rfl rfl lowered
    (fun primitive member ↦ by
      simp only [Core.Term.primitives, Core.Term.primitivesAll, List.append_nil,
        List.mem_singleton] at member
      subst member
      exact Certificate.assumption_booleanCond host representation)
    (fun _ member ↦ nomatch member)
    (fun _ _ found ↦ nomatch found) (fun _ member ↦ nomatch member)
    represented rfl rfl

/-- The JavaScript model rejects reading a block constant in its own initializer, before the block
declares it, and in a return statement before the block declares it, even when an outer binding has
the same name (ECMA-262 temporal dead zone). -/
example (host : JavaScript.Host) (env : JavaScript.Environment) (value : JavaScript.Value) :
    ¬ JavaScript.EvaluatesStatements host (("x", .number 0) :: env)
      [.constant none false "x" none (.identifier "x"), .«return» (.identifier "x")] value ∧
    ¬ JavaScript.EvaluatesStatements host (("x", .number 0) :: env)
      [.constant none false "y" none (.identifier "x"),
        .constant none false "x" none (.literal (.number 1)),
        .«return» (.identifier "y")] value ∧
    ¬ JavaScript.EvaluatesStatements host (("x", .number 0) :: env)
      [TypeScript.Statement.«return» (.identifier "x"),
        .constant none false "x" none (.literal (.number 1))] value := by
  have stuck : ∀ {blocked}, "x" ∈ blocked →
      ∀ {v}, ¬ JavaScript.Evaluates host (JavaScript.mask blocked (("x", .number 0) :: env))
        (.identifier "x") v := fun mem _ eval ↦ by
    generalize he : TypeScript.Expression.identifier "x" = e at eval
    cases eval with
    | identifier looked =>
      cases he; rw [JavaScript.lookup_mask_of_mem mem] at looked; cases looked
    | _ => cases he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with | constant _ init _ => exact stuck (by simp [JavaScript.declaredNames]) init
  · cases h with | constant _ init _ => exact stuck (by simp [JavaScript.declaredNames]) init
  · cases h with | «return» init => exact stuck (by simp [JavaScript.declaredNames]) init

/-- The JavaScript model rejects declaring the same block constant twice in one block. -/
example (host : JavaScript.Host) (env : JavaScript.Environment) (value : JavaScript.Value) :
    ¬ JavaScript.EvaluatesStatements host env
      [.constant none false "x" none (.literal (.number 1)),
        .constant none false "x" none (.literal (.number 2)),
        .«return» (.identifier "x")] value := by
  intro h
  cases h with
  | constant absent _ _ => exact absent (by simp [JavaScript.declaredNames])

/-- info: [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval
  let lowering : Effect.TermContext := { theory := `Called, readers := [] }
  -- A constant that rebinds a variable of a function around it, which the constant would hold in
  -- its temporal dead zone where its value reads the variable.
  let rebound : Core.Term := .lambda [⟨.name "s", none⟩] (.lambda [⟨.name "t", none⟩]
    (.bind "s" (.call (.bound "f") [.bound "s", .bound "t"]) (.bound "s")))
  let freshened := rebound.freshen [] []
  [Effect.lowerBody lowering
      (.lambda [⟨.name "first", none⟩, ⟨.name "undefined", none⟩] (.bound "first"))
      matches .error .forbiddenBinder,
    Effect.ownNames [] (.lambda [⟨.name "x", none⟩, ⟨.name "x", none⟩] (.bound "x")) == false,
    Effect.lowerBody lowering
      (.lambda [⟨.name "eval", none⟩] (.bound "eval")) matches .error .forbiddenBinder,
    Effect.lowerBody lowering
      (.lambda [⟨.name "x'", none⟩] (.bound "x'")) matches .error .forbiddenBinder,
    Core.freshName [] "x'" == "x_" && Core.freshName ["x_"] "x'" == "x__1",
    Effect.ownNames [] (.bind "x" (.number 1) (.bind "x" (.number 2) (.bound "x"))) == false,
    Effect.ownNames [] rebound == false,
    -- Sibling arguments, and a value and the body that binds it, declare their constants in one
    -- block, so they bind no name twice.
    Effect.ownNames [] (.call (.bound "f")
      [.bind "x" (.number 1) (.bound "x"), .bind "x" (.number 2) (.bound "x")]) == false,
    Effect.ownNames [] (.bind "y" (.bind "x" (.number 1) (.bound "x"))
      (.bind "x" (.number 2) (.bound "y"))) == false,
    -- The branches of a choice are blocks of their own, which the arguments after the choice
    -- continue.
    Effect.ownNames [] (.primitive .booleanCond [.bound "c", .bind "x" (.number 1) (.bound "x"),
      .bind "x" (.number 2) (.bound "x")]),
    Effect.ownNames [] (.call (.bound "f") [.primitive .booleanCond [.bound "c",
      .bind "x" (.number 1) (.bound "x"), .number 2], .bind "x" (.number 3) (.bound "x")]) == false,
    -- Sibling functions bind the same name in scopes of their own.
    Effect.ownNames [] (.array [.lambda [⟨.name "x", none⟩] (.bound "x"),
      .lambda [⟨.name "x", none⟩] (.bound "x")]),
    Effect.ownNames [] freshened && match Effect.lowerTerm lowering freshened with
      | .ok expression =>
        expression.print == "(s) => (t) => {\nconst s_1 = f(s, t);\nreturn s_1;\n}"
      | .error _ => false,
    TypeScript.Expression.print (.arrow [] [] .inline none
        (.expression (.member (.object [.mk none "a" (.literal (.number 1))]) "a")))
      == "() => ({ a: 1 }.a)",
    Core.Term.captureFree calledInterpretation (some `Called)
      (.lambda [⟨.name "first", none⟩, ⟨.name "called", none⟩]
        (.global calledReference [])) == false]

/-- A {lit}`Unit → ℕ` call lowers to a zero-argument call, a tail choice with a binding lowers to
an {lit}`if`/`else` block, and a top-level {lit}`Unit → ℕ` declaration is certified directly at
{name}`Translator.Certificate.Represents`, all checked by the kernel of Lean. -/
example (host : JavaScript.Host) (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = []) (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering (.call (.bound "thunk") [.unit]) = .ok body)
    (environment : JavaScript.Environment) (thunk : Unit → ℕ)
    (represented : Certificate.RepresentsContext host representation environment
      [("thunk", .unary .unit .natural)] (thunk, ())) :
    ∃ value, JavaScript.EvaluatesBody host environment body value ∧
      Certificate.Represents host representation .natural value (thunk ()) :=
  Certificate.computes_of_lowerBody (context := [("thunk", .unary .unit .natural)])
    (type := .natural) (meaning := fun values ↦ values.1 ())
    host representation readers rfl rfl lowered (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h) represented rfl rfl

example (host : JavaScript.Host) (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = []) (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering
        (.primitive .booleanCond
          [.bound "flag", .bind "value" (.number 1) (.bound "value"), .number 2]) = .ok body)
    (environment : JavaScript.Environment) (flag : Bool)
    (represented : Certificate.RepresentsContext host representation environment
      [("flag", .boolean)] (flag, ())) :
    ∃ value, JavaScript.EvaluatesBody host environment body value ∧
      Certificate.Represents host representation .natural value (cond flag (1 : ℕ) (2 : ℕ)) :=
  Certificate.computes_of_lowerBody (context := [("flag", .boolean)]) (type := .natural)
    (meaning := fun values ↦ cond values.1 (1 : ℕ) (2 : ℕ))
    host representation readers rfl rfl lowered
    (fun _ m ↦ by
      simp only [Core.Term.primitives, Core.Term.primitivesAll, List.append_nil,
        List.mem_singleton] at m
      subst m; exact Certificate.assumption_booleanCond host representation)
    (fun _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h) represented rfl rfl

example (host : JavaScript.Host) (representation : Certificate.Representation calledInterpretation)
    (context : Effect.Context) (written : context.mainModule = `Called) (signature : Core.TypeTerm)
    (plain : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 = .plain)
    (statement : TypeScript.Statement)
    (implemented : Effect.implementationOf context [] [] calledReference
      { text := "", addresses := [] } [] none signature
      { parameters := ["a"], term := .number 3 } = .ok statement)
    (environment : JavaScript.Environment) :
    ∃ value, JavaScript.Declares host environment statement value ∧
      Certificate.Represents host representation (.unary .unit .natural) value (fun _ ↦ (3 : ℕ)) :=
  Certificate.represents_of_implementationOf host representation
    (interpretation := calledInterpretation) (types := [.unit]) (result := .natural)
    (meaning := fun _ _ ↦ (3 : ℕ)) implemented rfl (by rw [written]; rfl) (fun _ h ↦ nomatch h)
    (fun _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun h ↦ absurd (plain.symm.trans h) (by decide))
    (fun h ↦ absurd (plain.symm.trans h) (by decide)) (fun _ ↦ rfl) rfl rfl
