module

meta import all TranslatorTest.RoundTrip
public meta import Certificate.Bundle
import Certificate.Implementation
public meta import Lean.Elab.Term
meta import Lean.Elab.Tactic
meta import Palette.Operations
meta import Translator.Fresh
meta import TypeScript.Print
meta import Translator.Lean.Body
meta import Translator.Lean.Reify.Declaration
meta import Translator.Target.Effect.Module
meta import Translator.Translate
import Binding.Effect.Cli.Filename
import Binding.Effect.Model
import Binding.Effect.Presentation.Colorimetry.Chromaticity
import Binding.Effect.Presentation.Colorimetry.Tristimulus
import Binding.Effect.Simulation.Coalgebra
import Binding.Effect.Simulation.Coalgebra.DeterministicAutomaton
import Binding.Effect.Simulation.Coalgebra.MealyMachine
import Binding.Effect.Simulation.Coalgebra.ResumptionCoalgebra
import Binding.Effect.Simulation.Coalgebra.SequenceCoalgebra
import Binding.Effect.Simulation.Coalgebra.StreamCoalgebra
import Binding.Effect.Simulation.Functor
import Binding.Effect.Simulation.Functor.BinaryCoproductFunctor
import Binding.Effect.Simulation.Functor.BinaryProductFunctor
import Binding.Effect.Simulation.Functor.EffectFunctor
import Binding.Effect.Simulation.Functor.ExponentFunctor
import Certificate.Implementation
import Translation.Instances
import Translation.Rules
import all Falkara.Cli.Filename
import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Coalgebra.DeterministicAutomaton
import all Falkara.Simulation.Coalgebra.MealyMachine
import all Falkara.Simulation.Coalgebra.ResumptionCoalgebra
import all Falkara.Simulation.Coalgebra.SequenceCoalgebra
import all Falkara.Simulation.Coalgebra.StreamCoalgebra
import all Falkara.Simulation.Functor
import all Falkara.Simulation.Functor.BinaryCoproductFunctor
import all Falkara.Simulation.Functor.BinaryProductFunctor
import all Falkara.Simulation.Functor.ExponentFunctor
import all Workspace.Box.Bool.If
import all Workspace.Box.BooleanAlgebra.And
import all Workspace.Box.BooleanAlgebra.Difference
import all Workspace.Box.BooleanAlgebra.Equivalent
import all Workspace.Box.BooleanAlgebra.ExclusiveOr
import all Workspace.Box.BooleanAlgebra.Implies
import all Workspace.Box.BooleanAlgebra.Not
import all Workspace.Box.BooleanAlgebra.Or
import all Workspace.Box.Field.Add
import all Workspace.Box.Field.Divide
import all Workspace.Box.Field.Multiply
import all Workspace.Box.Field.Subtract
import all Workspace.Box.LinearOrder.AtMost
import all Workspace.Box.LinearOrder.Equal
import all Workspace.Box.LinearOrder.LessThan
import all Workspace.Box.LinearOrder.Maximum
import all Workspace.Box.LinearOrder.Minimum
-- The kernel decides that a term is free of capture by the names that the lowering writes, which
-- the functions of the strings of Lean build.
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term
import all TypeScript.Name

/-!
# Lowering

The module defines the check that the certificate of the declaration applies to the functions of the
theory that the translator writes: for every function of Falkara Presentation, Falkara Cli, and
Falkara Simulation that the reading reads, at its monad and at the identity monad, the kernel of
Lean checks the theorem that the declaration that the implementation of the function is, wherever it
is one, gives, in an environment of its module, a value that, called with a value for every
parameter, gives a value that represents the definition applied to the values of the arguments, for
every type of every type parameter and carrier and every monad where the monad is a parameter, given
the assumptions that the model of JavaScript does not prove of the primitives that the body applies,
the representation of the declarations of the theory and of the structures that the body names, and
the primitive constructor that the translator writes for every bundled structure that the body
names, in the environment alone. Of a dual function and of a function that a stream pipes into, the
theorem claims as well that the value, called with a value for every parameter but the one that a
pipe gives, gives a function that, called with a value for that parameter, gives a value that
represents the definition applied to the values of the arguments, wherever the environment binds
the name of the declaration to a value that represents the definition. The check lists, for every
function, the form of its declaration and the assumptions and the declarations that the theorem
rests on, and for every function that it leaves out, the reason.

## Implementation Notes

The theorem instantiates the certificate at the body and the signature of the function, the
interpretation under which the function of its parameters that the body is means the definition
it was read from, as the round trip gives it, and the semantic types of the parameters and of the
result, and closes the conditions of the certificate that the body fixes, that the function of its
parameters lies in the covered fragment, that it binds no name that the expression of a declaration
or a constructor may read in its module, and that it means the definition, by the kernel of Lean,
which reduces them by definition, as the round trip closes the meaning of the body, or, where the
two steps of an unfold differ by the eta rule of pairs within an option, by the congruence by which
the round trip closes it. The kernel of Lean does not reduce the equality of two types of the core,
which the form of the declaration compares, so the theorem takes the form as the translator
computes it, the semantic type of the last parameter, a stream or a sequence, where a stream pipes
into the function, and the semantic type of the parameter that a pipe gives apart from those of the
rest. The check adds the theorem to no environment, so a condition that fails is
a type error of the kernel.

The assumptions of the rules whose templates are operators or literals of JavaScript are theorems
of the certificate, so the theorem discharges them by those theorems and rests on the rest alone. A
body that applies a primitive that the meaning of the core leaves out, whose assumption holds of
no signature, is left out, as the theorem would hold of it for no reason.

The forms of the fragment that no function of the theory takes are checked on terms of their own:
the call without arguments of a declaration that takes type parameters alone, by the theorem at an
interpretation of one such declaration, the refusal of a function and a binding of the name
{lit}`undefined`, the one value of the type of one value, and a term that captures the name of a
declaration of its module and does not in another.

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

open Translator Translator.Lean

public meta section

/-- Gives the primitives whose assumptions the certificate proves in the model of JavaScript. -/
abbrev provedPrimitives : List Core.Primitive := Certificate.provedPrimitives

/-- Gives the primitives that the meaning of the core leaves out, whose assumption holds of no
signature. -/
def unstatedPrimitives : List Core.Primitive :=
  [.streamZip, .sequenceDestruct, .computationFail]

end

meta section

-- The statement and the proof name the variables that the check binds by their names.
set_option hygiene false in
/-- Gives how the certificate of the declaration applies to a function with a body and a signature,
whose parameters take semantic types and whose result takes a semantic type, against a meaning,
under an interpretation, for every value of the variables of a list: the form of the declaration,
and the assumptions and the declarations of the theory that it rests on, where the kernel of Lean
accepts the theorem that instantiates it, with the proof that the function of its parameters that
the body is means the meaning by definition, or else, where a declaration is given, by the
congruence of the unfold that the term and the declaration both apply, or the reason why it does
not apply. -/
def certify (quantified : Array Lean.Expr) (interpretation : Lean.Expr) (body : Core.Body)
    (signature : Core.TypeTerm) (types : List Core.SemanticType) (result : Core.SemanticType)
    (meaning : Lean.Expr) (module : Lean.Name) (declaration : Option Lean.Name := none) :
    Lean.Elab.TermElabM (Except String String) := do
  if body.lambda.primitives.any unstatedPrimitives.contains then
    return .error "the body applies a primitive whose assumption the certificate does not state"
  let form := Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2
  -- Whether the last parameter takes a stream, or else a sequence, where it takes either.
  let streamed : Option Bool := match types.getLast? with
    | some (.stream _) => some true
    | some (.sequence _) => some false
    | _ => none
  if form == .pipeable && streamed.isNone then
    return .error "a stream pipes into the function at a parameter of another semantic type"
  let typesOf := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
  let values := Lean.mkApp2 (Lean.mkConst ``Core.Context.Denotation) typesOf
    (Lean.toExpr ([] : Core.Context))
  let term := Lean.mkApp (Lean.mkConst ``Core.Body.lambda) (Lean.toExpr body)
  let semantic := Lean.mkConst ``Core.SemanticType
  let semantics := Lean.mkApp (Lean.mkConst ``List [0]) semantic
  let type := Core.SemanticType.ofParameters types result
  let meaningType := Lean.mkForall `values .default values
    (Lean.mkApp2 (Lean.mkConst ``Core.SemanticType.Denotation) typesOf (Lean.toExpr type))
  let covered := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp (Lean.mkConst ``Core.Term.covered) term) (Lean.mkConst ``Bool.true)
  let captureFree := Lean.mkApp3 (Lean.mkConst ``Core.Term.captureFree) interpretation
    (Lean.toExpr (some module)) term
  let free := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool) captureFree
    (Lean.mkConst ``Bool.true)
  let denotation := Lean.mkApp4 (Lean.mkConst ``Core.Term.denote) interpretation
    (Lean.toExpr ([] : Core.Context)) term (Lean.toExpr type)
  let denotedType ← Lean.Meta.mkEq denotation (← Lean.Meta.mkSome meaningType meaning)
  -- The form of the declaration, which the kernel of Lean does not compute, as it does not reduce
  -- the equality of two types of the core, so the theorem takes it as the translator computes it.
  let formName ← match form with
    | .plain => `(Effect.FunctionForm.plain)
    | .dual => `(Effect.FunctionForm.dual)
    | .pipeable => `(Effect.FunctionForm.pipeable)
  -- The call with every argument, and the call that leaves out the argument that a pipe gives,
  -- where the environment binds the name of the declaration to a value that represents the
  -- function, the first of a dual function and the last, the stream, of every other.
  let represents ← `(Certificate.Represents host representation (.function (.ofList types) result)
    value (Certificate.ofParametersDenotation (meaning ())))
  let selfRepresents ← `(Certificate.Represents host representation
    (.function (.ofList types) result) self (Certificate.ofParametersDenotation (meaning ())))
  let meant ← `(Certificate.ofParametersDenotation (types := types) (result := result)
    (meaning ()))
  let codomain ← `(result.Denotation interpretation.types)
  let conclusion ← match form with
    | .dual => `(∃ value, JavaScript.Declares host environment statement value ∧ $represents ∧
        ∀ self,
          environment.lookup (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) =
            some self → $selfRepresents →
          Certificate.RepresentsFunction host representation (.ofList rest) false value []
            (.unary first result) (Certificate.Represents host representation (.unary first result))
            (Certificate.dataLastDenotation (first := first) (rest := rest) (codomain := $codomain)
              $meant))
    | .pipeable => `(∃ value, JavaScript.Declares host environment statement value ∧
        $represents ∧
        ∀ self,
          environment.lookup (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) =
            some self → $selfRepresents →
          Certificate.RepresentsFunction host representation (.ofList initial) false value []
              (.unary piped result)
              (Certificate.Represents host representation (.unary piped result))
              (Certificate.curriedLastDenotation (init := initial) (last := piped)
                (codomain := $codomain) $meant) ∧
            Certificate.RepresentsFunction host representation (.ofList (initial ++ [.unit])) false
              value [] (.unary piped result)
              (Certificate.Represents host representation (.unary piped result))
              (Certificate.unitLastDenotation (init := initial)
                (Certificate.curriedLastDenotation (init := initial) (last := piped)
                  (codomain := $codomain) $meant)))
    | .plain => `(∃ value, JavaScript.Declares host environment statement value ∧ $represents)
  -- Every other form ruled out by the form of the declaration, and `"args"` absent from dual reads.
  let dual ← if form == .dual then
      `(fun _ h ↦ by
        rw [writtenIn] at h
        have hFalse : (term.readNames interpretation (some written)).contains "args" = false := rfl
        exact Bool.noConfusion ((List.contains_iff_mem.mpr h).symm.trans hFalse))
    else `(fun isDual ↦ absurd (formed.symm.trans isDual) (by decide))
  let streams ← match form, streamed with
    | .pipeable, some true => `(fun _ ↦ ⟨_, .inl rfl⟩)
    | .pipeable, _ => `(fun _ ↦ ⟨_, .inr rfl⟩)
    | _, _ => `(fun isPipeable ↦ absurd (formed.symm.trans isPipeable) (by decide))
  let unitName ←
    if Effect.isUnitParameters signature.parametersAndResult.1 then `(true) else `(false)
  let unitParam ← if Effect.isUnitParameters signature.parametersAndResult.1 then
      `(fun _ ↦ rfl)
    else `(fun h ↦ absurd (isUnit.symm.trans h) (by decide))
  -- Whether the kernel accepts the theorem, given the proof that the term means the meaning.
  let accepts := fun (denotedValue : Lean.Expr) ↦
  Lean.Meta.withLetDecl `interpretation (Lean.mkConst ``Core.Interpretation) interpretation
      fun interpretationVariable ↦
    Lean.Meta.withLetDecl `body (Lean.mkConst ``Core.Body) (Lean.toExpr body) fun bodyVariable ↦
    Lean.Meta.withLetDecl `signature (Lean.mkConst ``Core.TypeTerm) (Lean.toExpr signature)
      fun signatureVariable ↦
    Lean.Meta.withLetDecl `term (Lean.mkConst ``Core.Term)
      (Lean.mkApp (Lean.mkConst ``Core.Body.lambda) bodyVariable) fun termVariable ↦
    Lean.Meta.withLetDecl `types semantics (Lean.toExpr types) fun typesVariable ↦
    Lean.Meta.withLetDecl `result semantic (Lean.toExpr result) fun resultVariable ↦
    Lean.Meta.withLetDecl `type semantic (Lean.toExpr type) fun typeVariable ↦
    Lean.Meta.withLetDecl `first semantic (Lean.toExpr (types.headD .unit)) fun firstVariable ↦
    Lean.Meta.withLetDecl `rest semantics (Lean.toExpr types.tail) fun restVariable ↦
    Lean.Meta.withLetDecl `initial semantics (Lean.toExpr types.dropLast) fun initialVariable ↦
    Lean.Meta.withLetDecl `piped semantic (Lean.toExpr (types.getLastD .unit))
      fun pipedVariable ↦
    Lean.Meta.withLetDecl `meaning meaningType meaning fun meaningVariable ↦
    Lean.Meta.withLetDecl `proved (Lean.mkApp (Lean.mkConst ``List [0])
      (Lean.mkConst ``Core.Primitive)) (Lean.toExpr provedPrimitives) fun provedVariable ↦
    Lean.Meta.withLetDecl `covered covered
      (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
        (Lean.mkApp (Lean.mkConst ``Core.Term.covered) term)) fun coveredVariable ↦
    Lean.Meta.withLetDecl `written (Lean.mkConst ``Lean.Name) (Lean.toExpr module)
      fun writtenVariable ↦
    Lean.Meta.withLetDecl `free free
      (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) captureFree)
      fun freeVariable ↦
    Lean.Meta.withLetDecl `denoted denotedType denotedValue fun denotedVariable ↦ do
      let statement ← `(∀ (host : JavaScript.Host)
          (representation : Certificate.Representation interpretation)
          (context : Effect.Context) (bundles : List Core.Reference)
          (functions : List (Lean.Name × String)) (reference : Core.Reference)
          (documentation : Core.Documentation) (typeParameters : List String)
          (monad : Option Core.FunctionMonad) (statement : TypeScript.Statement),
        Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
          $formName →
        Effect.isUnitParameters signature.parametersAndResult.1 = $unitName →
        Effect.implementationOf context bundles functions reference documentation typeParameters
          monad signature body = .ok statement →
        context.mainModule = written →
        ∀ (environment : JavaScript.Environment),
        (∀ primitive ∈ term.primitives.flatMap Certificate.grounds, primitive ∉ proved →
          Certificate.Assumption host representation primitive) →
        (∀ global ∈ term.globals, Certificate.Global host representation
          (context.termContext bundles functions monad) environment global) →
        (∀ reference interpreted, interpretation.structure? reference = some interpreted →
          Certificate.Structure host representation
            (context.termContext bundles functions monad) environment reference interpreted) →
        (∀ bundle ∈ interpretation.bundles, Certificate.Constructs host
          (context.termContext bundles functions monad) environment bundle.1 bundle.2) →
        $conclusion)
      let certificate ← `(Certificate.represents_of_implementationOf host representation
            (types := types) (result := result) implemented covered
            (by rw [writtenIn]; exact free)
            (fun primitive member ↦ Certificate.assumption_of_grounds host representation
              fun ground grounded ↦ assumed ground (List.mem_flatMap.mpr ⟨_, member, grounded⟩))
            named structured (fun bundle member ↦
              Certificate.bundle_of_constructs host (constructed bundle member))
            $dual $streams $unitParam rfl denoted)
      let certificate ← match form with
        | .dual => `(by
            obtain ⟨value, declared, represents⟩ := $certificate
            exact ⟨value, declared, represents, fun self bound selfRepresents ↦
              Certificate.representsFunction_dataLastDenotation_of_implementationOf host
                representation implemented formed bound (first := first) (types := rest) rfl
                (Certificate.representsFunction_of_represents host representation selfRepresents)
                declared⟩)
        | .pipeable => `(by
            obtain ⟨value, declared, represents⟩ := $certificate
            exact ⟨value, declared, represents, fun self bound selfRepresents ↦
              Certificate.representsFunction_curriedLastDenotation_of_implementationOf host
                representation implemented formed bound (types := initial) (piped := piped) rfl
                (Certificate.representsFunction_of_represents host representation selfRepresents)
                declared⟩)
        | .plain => pure certificate
      let proof ←
        `(fun host representation _ _ _ _ _ _ _ _ formed isUnit implemented writtenIn _ assumed
          named structured constructed ↦ $certificate)
      let statementExpression ← Lean.Elab.Term.elabType statement
      let proofExpression ← Lean.Elab.Term.elabTermEnsuringType proof (some statementExpression)
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let fixed := #[interpretationVariable, bodyVariable, signatureVariable, termVariable,
        typesVariable, resultVariable, typeVariable, firstVariable, restVariable, initialVariable,
        pipedVariable, meaningVariable, provedVariable,
        coveredVariable, writtenVariable, freeVariable, denotedVariable]
      let type ← Lean.instantiateMVars (← Lean.Meta.mkForallFVars quantified
        (← Lean.Meta.mkLetFVars fixed statementExpression))
      let value ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars quantified
        (← Lean.Meta.mkLetFVars fixed proofExpression))
      let declaration := Lean.Declaration.thmDecl
        { name := `certificate, levelParams := [], type, value }
      let options := Lean.maxHeartbeats.set (← Lean.getOptions) 0
      return (← Lean.getEnv).addDeclCore (Lean.Core.getMaxHeartbeats options).toUSize
        (Lean.maxRecDepth.get options).toUSize declaration none matches .ok _
  let assumed :=
    ((body.lambda.primitives.flatMap Certificate.grounds).eraseDups.filter
      (!provedPrimitives.contains ·)).map (·.word)
  -- A declaration by its number of arguments, `0` where the term names it without a call, and
  -- `()` where it calls it with none.
  let named := body.lambda.globals.eraseDups.map fun
    | (reference, none) => s!"{reference.declaration}/0"
    | (reference, some 0) => s!"{reference.declaration}()"
    | (reference, some arity) => s!"{reference.declaration}/{arity}"
  let declared := match form with
    | .plain => "an arrow function"
    | .dual => "a dual function with and without the first argument"
    | .pipeable => "a function that a stream pipes into with and without the stream"
  let certified :=
    s!"certified as {declared} by the assumptions {assumed} and the declarations {named}"
  if ← accepts (← Lean.Meta.mkEqRefl denotation) then return .ok certified
  -- The term means the definition by the congruence of the unfold that both apply, at steps that
  -- differ by the eta rule of pairs within an option, as the round trip closes it, stated of the
  -- meaning that the kernel reduces the denotation to.
  let some declaration := declaration | return .error "the kernel refuses the certificate"
  let .ok reduced := Lean.Kernel.whnf (← Lean.getEnv) (← Lean.getLCtx) denotation
    | return .error "the kernel refuses the certificate"
  let someMeaning ← Lean.Meta.mkSome meaningType meaning
  if let some proof ← closeDenotationEq declaration reduced someMeaning then
    if ← accepts proof then
      return .ok s!"{certified}, its meaning by a congruence"
  return .error "the kernel refuses the certificate"

/-- Gives the modules of the core that the modules of functions of a package take, as the translator
reads them whole, by their modules of the theory, beside the heartbeats of a command. -/
def implementedModulesOf (package : Lean.Name) (names : List Lean.Name) :
    Lean.MetaM (List (Lean.Name × Core.Module Core.TypeTerm Core.Argument Core.Schema)) :=
  withTheReader Lean.Core.Context ({ · with maxHeartbeats := 0 }) do
    let modules ← names.mapM fun name ↦ return (← declarationReferenceOf package name).module
    modules.eraseDups.mapM fun module ↦ return (module, ← implementedModuleOf package module)

/-- Gives how the certificate of the declaration applies to a function of a package with a body, at
the monad of the function or at the identity monad, simplified within its module as the translator
writes it, against the definition as the round trip states it, or the reason why it does not
apply. -/
def declarationCertificateOf (bundles : List (Core.Reference ×
      List (Core.TypeParameter Core.Argument) × List (Core.Field Core.TypeTerm)))
    (modules : List (Lean.Name × Core.Module Core.TypeTerm Core.Argument Core.Schema))
    (package name : Lean.Name) (body : Core.Body) (atIdentity : Bool) :
    Lean.Elab.TermElabM (Except String String) := do
  let some (monad, signature) := (← declarationsOf package name).findSome? fun
      | .function _ _ _ _ monad signature _ =>
        if (monad == some .identity) == atIdentity then some (monad, signature) else none
      | _ => none
    | return .error "the function has no declaration at the monad"
  let reference ← declarationReferenceOf package name
  let some module := modules.lookup reference.module
    | return .error "the module of the function has no module of the core"
  let body := Effect.simplifiedOf module reference monad body
  withStatement bundles package name body atIdentity fun quantified interpretation type meaning ↦ do
    let (types, result) := match body.parameters.length, type with
      | 0, rest => ([], rest)
      | _, .function domains codomain => (domains.toList, codomain)
      | _, rest => ([], rest)
    let typesOf := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
    let values := Lean.mkApp2 (Lean.mkConst ``Core.Context.Denotation) typesOf
      (Lean.toExpr ([] : Core.Context))
    certify quantified interpretation body signature types result
      (Lean.mkLambda `values .default values meaning) reference.module (some name)

end

/--
info: [("Falkara.Presentation.Tristimulus.add",
    "certified as a dual function with and without the first argument by the assumptions [rationalAdd] and the declarations []"),
  ("Falkara.Presentation.Tristimulus.scale",
    "certified as a dual function with and without the first argument by the assumptions [rationalMultiply] and the declarations []"),
  ("Falkara.Presentation.Chromaticity.z",
    "certified as an arrow function by the assumptions [rationalSubtract, rationalLiteral] and the declarations []"),
  ("Falkara.Presentation.Chromaticity.ofTristimulus",
    "certified as an arrow function by the assumptions [rationalAdd, optionMap₂, rationalDivide] and the declarations []"),
  ("Falkara.Cli.isPortableFilenameCharacter",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.portableFilenameCharacters/0]"),
  ("Falkara.Cli.isPortableFilename",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.maximumFilenameLength/0, Falkara.Cli.isPortableFilenameCharacter/1]"),
  ("Falkara.Cli.hasLeadingHyphenMinus",
    "certified as an arrow function by the assumptions [optionAny, arrayHead] and the declarations []"),
  ("Falkara.Cli.hasTrailingPeriod",
    "certified as an arrow function by the assumptions [optionAny, arrayLast] and the declarations []"),
  ("Falkara.Cli.isReservedName",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.reservedNames/0]"),
  ("Falkara.Cli.isFilename",
    "certified as an arrow function by the assumptions [naturalAdd, stringPush] and the declarations [Falkara.Cli.isPortableFilenameCharacter/1, Falkara.Cli.maximumFilenameLength/0, Falkara.Cli.reservedNames/0]")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let declarations := [`Falkara.Presentation, `Falkara.Cli].flatMap fun package ↦
    (environment.header.moduleNames.toList.filter package.isPrefixOf).flatMap fun module ↦
      (Source.moduleOf environment module).declarations.map (package, ·)
  let names ← declarations.filterM fun (_, name) ↦ return (← kindOf name) matches .function
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  let modules ← [`Falkara.Presentation, `Falkara.Cli].flatMapM fun package ↦
    implementedModulesOf package (names.filterMap fun (found, name) ↦
      if found == package then some name else none)
  -- Every function takes the heartbeats of a command of its own.
  names.mapM fun (package, name) ↦ Lean.withCurrHeartbeats do
    match ← bodyOf context package name with
    | .error _ => return (name.toString, "the body has no term of the core")
    | .ok body =>
      let certificate :=
        declarationCertificateOf (← bundlesOf package) modules package name body false
      return (name.toString, match ← Lean.withoutModifyingEnv certificate with
        | .ok result | .error result => result)

/--
info: [("Falkara.Simulation.MealyMachine.behavior",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [streamMapAccum] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.steps",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [streamMapAccum] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [monadMap] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.mapOutput at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.mapInput",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.series",
    "certified as a dual function with and without the first argument by the assumptions [monadBind, monadMap] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.series at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.parallel",
    "certified as a dual function with and without the first argument by the assumptions [monadMap₂] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.parallel at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.ofFunction",
    "certified as an arrow function by the assumptions [monadPure] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.ofFunction at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.identity",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.MealyMachine.ofFunction/1]"),
  ("Falkara.Simulation.MealyMachine.identity at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.MealyMachine.ofFunction/1]"),
  ("Falkara.Simulation.MealyMachine.feedback",
    "certified as an arrow function by the assumptions [monadMap] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.feedback at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.behaviorM",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [monadicStreamMapAccum, monadMap] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.stepsM",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [monadicStreamMapAccum, monadMap] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [streamMap, streamScan] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine",
    "certified as an arrow function by the assumptions [monadMap] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [monadicStreamMap, monadicStreamScan] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior",
    "certified as an arrow function by the assumptions [sequenceUnfold, optionMap] and the declarations [], its meaning by a congruence"),
  ("Falkara.Simulation.SequenceCoalgebra.steps",
    "certified as an arrow function by the assumptions [sequenceUnfold, optionMap] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [monadMap, optionMap] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [optionMap] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM",
    "certified as an arrow function by the assumptions [monadicStreamUnfoldOption, monadMap, optionMap] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.stepsM",
    "certified as an arrow function by the assumptions [monadicStreamUnfoldOption, monadMap, optionMap] and the declarations []"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra",
    "certified as an arrow function by the assumptions [monadMap, sumGetRight] and the declarations []"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra at the identity monad",
    "certified as an arrow function by the assumptions [sumGetRight] and the declarations []"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.behavior/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.steps/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.behaviorM/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.stepsM",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.stepsM/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel",
    "certified as an arrow function by the assumptions [resumptionUnfold, sumMap] and the declarations []"),
  ("Falkara.Simulation.ResumptionCoalgebra.channelM",
    "certified as an arrow function by the assumptions [monadicResumptionUnfold, monadMap, sumMap] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.behavior",
    "certified as an arrow function by the assumptions [streamUnfold] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.steps",
    "certified as an arrow function by the assumptions [streamUnfold] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [monadMap] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.behaviorM",
    "certified as an arrow function by the assumptions [monadicStreamUnfold, monadMap] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM",
    "certified as an arrow function by the assumptions [monadicStreamUnfold, monadMap] and the declarations []")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let names := (environment.header.moduleNames.toList.filter (`Falkara.Simulation).isPrefixOf)
    |>.flatMap fun module ↦ (Source.moduleOf environment module).declarations
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  let bundles ← bundlesOf `Falkara.Simulation
  let modules ← implementedModulesOf `Falkara.Simulation
    (← names.filterM fun name ↦ return (← kindOf name) matches .function)
  -- Every function takes the heartbeats of a command of its own.
  names.flatMapM fun name ↦ Lean.withCurrHeartbeats do
    unless (← kindOf name) matches .function do return []
    let .ok body ← bodyOf context `Falkara.Simulation name
      | return [(name.toString, "the body has no term of the core")]
    let certifyAt := fun (atIdentity : Bool) (term : Core.Term) ↦ do
      match ← Lean.withoutModifyingEnv (declarationCertificateOf bundles modules
          `Falkara.Simulation name { body with term } atIdentity) with
      | .ok result | .error result => return result
    let generic ← certifyAt false body.term
    match ← functionMonadsOf rules (← Lean.getConstInfo name) with
    | some readings =>
      match readings.find? (·.2 == .identity), Core.Term.atIdentity name 4096 body.term with
      | some _, .ok erased =>
        return [(name.toString, generic),
          (s!"{name} at the identity monad", ← certifyAt true erased)]
      | _, _ => return [(name.toString, generic)]
    | none => return [(name.toString, generic)]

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
    Certificate.Computes host representation environment (Effect.expressionOf body) .natural
      (3 : ℕ) :=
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
    Core.Term.covered .unit && Effect.lowerBody lowering .unit matches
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
    Certificate.Computes host representation environment (Effect.expressionOf body) .natural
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
      · exact Certificate.assumption_booleanCond host representation
      · exact Certificate.assumption_naturalLessEqual host representation)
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
    Certificate.Computes host representation environment (Effect.expressionOf body)
      (.binary .natural .natural .natural)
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

/-- Looking up a masked name always returns {lit}`none`. -/
private theorem lookup_mask_of_mem {blocked : List String} {name : String} (h : name ∈ blocked) :
    ∀ (env : JavaScript.Environment), (JavaScript.mask blocked env).lookup name = none
  | [] => rfl
  | (k, _) :: rest => by
    simp only [JavaScript.mask, List.filter_cons]
    by_cases hk : k = name
    · subst hk
      simp only [List.contains_iff_mem.mpr h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact lookup_mask_of_mem h rest
    · split
      · simp only [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hk)]
        exact lookup_mask_of_mem h rest
      · exact lookup_mask_of_mem h rest

/-- The JavaScript model rejects reading a block constant in its own initializer even when an outer
binding has the same name (ECMA-262 temporal dead zone). -/
example (host : JavaScript.Host) (env : JavaScript.Environment) (value : JavaScript.Value) :
    ¬ JavaScript.EvaluatesStatements host (("x", .number 0) :: env)
      [.constant none false "x" none (.identifier "x"), .«return» (.identifier "x")] value := by
  intro h
  cases h with
  | constant _ init _ =>
    generalize he : TypeScript.Expression.identifier "x" = e at init
    cases init with
    | identifier looked =>
      cases he
      rw [lookup_mask_of_mem (by simp [JavaScript.declaredNames])] at looked
      cases looked
    | _ => cases he

/-- The JavaScript model rejects reading a block constant declared later in the same block even when
an outer binding has the same name (ECMA-262 hoisted temporal dead zone). -/
example (host : JavaScript.Host) (env : JavaScript.Environment) (value : JavaScript.Value) :
    ¬ JavaScript.EvaluatesStatements host (("x", .number 0) :: env)
      [.constant none false "y" none (.identifier "x"),
        .constant none false "x" none (.literal (.number 1)),
        .«return» (.identifier "y")] value := by
  intro h
  cases h with
  | constant _ init _ =>
    generalize he : TypeScript.Expression.identifier "x" = e at init
    cases init with
    | identifier looked =>
      cases he
      rw [lookup_mask_of_mem (by simp [JavaScript.declaredNames])] at looked
      cases looked
    | _ => cases he

/-- The JavaScript model rejects declaring the same block constant twice in one block. -/
example (host : JavaScript.Host) (env : JavaScript.Environment) (value : JavaScript.Value) :
    ¬ JavaScript.EvaluatesStatements host env
      [.constant none false "x" none (.literal (.number 1)),
        .constant none false "x" none (.literal (.number 2)),
        .«return» (.identifier "x")] value := by
  intro h
  cases h with
  | constant absent _ _ => exact absent (by simp [JavaScript.declaredNames])

/-- info: [true, true, true, true, true, true, true, true, true, true, true] -/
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

/--
info: [("Workspace.Box.Field.add",
    "certified as a dual function with and without the first argument by the assumptions [rationalAdd] and the declarations []"),
  ("Workspace.Box.Field.subtract",
    "certified as a dual function with and without the first argument by the assumptions [rationalSubtract] and the declarations []"),
  ("Workspace.Box.Field.multiply",
    "certified as a dual function with and without the first argument by the assumptions [rationalMultiply] and the declarations []"),
  ("Workspace.Box.Field.divide",
    "certified as a dual function with and without the first argument by the assumptions [optionGetD, rationalDivide, rationalLiteral] and the declarations []"),
  ("Workspace.Box.LinearOrder.minimum",
    "certified as a dual function with and without the first argument by the assumptions [rationalMinimum] and the declarations []"),
  ("Workspace.Box.LinearOrder.maximum",
    "certified as a dual function with and without the first argument by the assumptions [rationalMaximum] and the declarations []"),
  ("Workspace.Box.LinearOrder.lessThan",
    "certified as an arrow function by the assumptions [rationalLessThan] and the declarations []"),
  ("Workspace.Box.LinearOrder.atMost",
    "certified as an arrow function by the assumptions [rationalLessEqual] and the declarations []"),
  ("Workspace.Box.LinearOrder.equal",
    "certified as an arrow function by the assumptions [rationalEquals] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.and", "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.or", "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.not", "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.implies",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.exclusiveOr",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.equivalent",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.difference",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.Bool.if", "certified as an arrow function by the assumptions [] and the declarations []")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let rational := Lean.mkConst ``Rat
  let boolean := Lean.mkConst ``Bool
  let toType : Palette.Operand → Core.TypeTerm
    | .rational => .rational
    | .boolean => .boolean
  let toSemantic : Palette.Operand → Core.SemanticType
    | .rational => .rational
    | .boolean => .boolean
  (← Palette.operations).mapM fun operation ↦ do
    let (_, term) ← operation.coreTermOf rules rational boolean
    let body : Core.Body := { parameters := operation.ports.map (·.1), term }
    let signature := Core.TypeTerm.function []
      (operation.ports.map fun (name, operand) ↦ .mk name (toType operand)) (toType operation.value)
    let types := operation.ports.map (toSemantic ·.2)
    let result := toSemantic operation.value
    let meaning := Lean.mkLambda `values .default (Lean.mkConst ``Unit) (Lean.mkConst operation.box)
    let certificate := certify #[] (Lean.mkConst ``calledInterpretation) body signature types result
      meaning `Workspace (some operation.box)
    return (operation.box.toString, match ← Lean.withoutModifyingEnv certificate with
      | .ok outcome | .error outcome => outcome)

/-- A top-level function taking the one value of the type of one value lowers to a zero-parameter
arrow function whose representation composes directly with calls without arguments, and a tail
choice whose branch binds a value lowers to an {lit}`if`/`else` block that keeps its meaning, both
certified by the kernel of Lean. -/
example (host : JavaScript.Host)
    (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = [])
    (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering
        (.call (.bound "thunk") [.unit]) = .ok body)
    (environment : JavaScript.Environment) (thunk : Unit → ℕ)
    (represented : Certificate.RepresentsContext host representation environment
      [("thunk", .unary .unit .natural)] (thunk, ())) :
    Certificate.Computes host representation environment (Effect.expressionOf body) .natural
      (thunk ()) :=
  Certificate.computes_of_lowerBody (context := [("thunk", .unary .unit .natural)])
    (type := .natural) (meaning := fun values ↦ values.1 ())
    host representation readers rfl rfl lowered
    (fun _ member ↦ nomatch member) (fun _ member ↦ nomatch member)
    (fun _ _ found ↦ nomatch found) (fun _ member ↦ nomatch member)
    represented rfl rfl

/-- A tail choice whose branch binds a value lowers to a block of {lit}`if`/`else` that keeps its
meaning, certified by the kernel of Lean. -/
example (host : JavaScript.Host)
    (representation : Certificate.Representation calledInterpretation)
    (lowering : Effect.TermContext) (readers : lowering.readers = [])
    (body : TypeScript.Body)
    (lowered : Effect.lowerBody lowering
        (.primitive .booleanCond
          [.bound "flag", .bind "value" (.number 1) (.bound "value"), .number 2]) = .ok body)
    (environment : JavaScript.Environment) (flag : Bool)
    (represented : Certificate.RepresentsContext host representation environment
      [("flag", .boolean)] (flag, ())) :
    Certificate.Computes host representation environment (Effect.expressionOf body) .natural
      (cond flag (1 : ℕ) (2 : ℕ)) :=
  Certificate.computes_of_lowerBody (context := [("flag", .boolean)]) (type := .natural)
    (meaning := fun values ↦ cond values.1 (1 : ℕ) (2 : ℕ))
    host representation readers rfl rfl lowered
    (fun primitive member ↦ by
      simp only [Core.Term.primitives, Core.Term.primitivesAll, List.append_nil,
        List.mem_singleton] at member
      subst member
      exact Certificate.assumption_booleanCond host representation)
    (fun _ member ↦ nomatch member)
    (fun _ _ found ↦ nomatch found) (fun _ member ↦ nomatch member)
    represented rfl rfl

/-- A top-level {lit}`Unit → ℕ` declaration is certified at
{name}`Translator.Certificate.Represents`, and its conclusion composes directly as a
{name}`Translator.Certificate.Global` hypothesis for callers without any adapter. -/
example (host : JavaScript.Host)
    (representation : Certificate.Representation calledInterpretation)
    (context : Effect.Context) (written : context.mainModule = `Called)
    (signature : Core.TypeTerm)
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
    (meaning := fun _ _ ↦ (3 : ℕ))
    implemented rfl (by rw [written]; rfl) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
    (fun h ↦ absurd (plain.symm.trans h) (by decide))
    (fun h ↦ absurd (plain.symm.trans h) (by decide)) (fun _ ↦ rfl) rfl rfl

/-- The primitive constructor of a bundled structure applying a root of another module is certified
by {name}`Translator.Certificate.primitive_of_declares_label`. -/
example (host : JavaScript.Host) (context : Effect.Context)
    (reference label : Core.Reference) (primitive : Core.Documentation)
    (typeParameters : List (Core.TypeParameter Core.Argument))
    (fields : List (Core.Field Core.TypeTerm)) (environment : JavaScript.Environment)
    (function pipeValue : JavaScript.Value) (key : String)
    (declared : JavaScript.Declares host environment
      (Effect.primitiveOf context reference (.label label primitive) typeParameters fields)
      function)
    (pipeAbsent : "pipe" ∉ fields.map (·.name)) (keyAbsent : key ∉ fields.map (·.name))
    (piped : JavaScript.Evaluates host environment
      (Effect.theoryMemberOf context.theory context.mainModule label (Effect.pipeNameOf label))
      pipeValue)
    (branded : JavaScript.Evaluates host environment
      (Effect.theoryMemberOf context.theory context.mainModule label (Effect.typeIdNameOf label))
      (.string key)) :
    Certificate.Primitive host function (fields.map (·.name)) :=
  Certificate.primitive_of_declares_label host declared pipeAbsent keyAbsent piped branded
