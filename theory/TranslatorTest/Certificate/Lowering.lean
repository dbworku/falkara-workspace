module

meta import all TranslatorTest.RoundTrip
public meta import Certificate.Lowering
public meta import Lean.Elab.Term
meta import Lean.Elab.Tactic
meta import Translator.Lean.Body
meta import Translator.Translate
import Binding.Effect.Cli.Filename
import Binding.Effect.Presentation.Colorimetry.Chromaticity
import Binding.Effect.Presentation.Colorimetry.Tristimulus
import Certificate.Lowering
import Translation.Instances
import Translation.Rules
import all Falkara.Cli.Filename
import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
import all Falkara.References

/-!
# Lowering

The module defines the check that the certificate of the lowering applies to the functions of the
theory that the translator writes: for every function of Falkara Presentation and Falkara Cli that
the reading reads, the kernel of Lean checks the theorem that the expression of the body that the
lowering without readers gives the term of the function, wherever it gives one, evaluates, in an
environment that represents the parameters of the function, to a value that represents the
function of Lean applied to the values of the parameters, given the assumptions that the model of
JavaScript does not prove of the primitives that the body applies, and the representation of the
declarations of the theory and of the structures that it names. The check lists, for every
function, the assumptions and the declarations that the theorem rests on.

## Implementation Notes

The theorem instantiates the certificate at the body, the interpretation under which the body means
the definition it was read from, the context of its parameters, and the meaning that applies the
definition to the values of the parameters, and closes the two conditions of the certificate that
the term fixes, that the term lies in the covered fragment and that it means that value, by the
kernel of Lean, which reduces both by definition, as the round trip closes the meaning of the body.
The check adds the theorem to no environment, so a condition that fails is a type error of the
kernel.

The assumptions of the rules whose templates are operators or literals of JavaScript are theorems
of the certificate, so the theorem discharges them by those theorems and rests on the rest alone.

The check compares the result with its expected value by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Lean

public meta section

/-- Gives the primitives whose assumptions the certificate proves in the model of JavaScript. -/
def provedPrimitives : List Core.Primitive :=
  [.booleanTrue, .booleanFalse, .booleanAnd, .booleanNot, .naturalLessEqual, .characterEquals,
    .characterNotEquals]

end

meta section

-- The statement and the proof name the variables that the check binds by their names.
set_option hygiene false in
/-- Gives how the certificate of the lowering applies to the body of a function of a package, the
assumptions and the declarations of the theory that it rests on where the kernel of Lean accepts
the theorem that instantiates it, or the reason why it does not apply. -/
def certificateOf (package name : Lean.Name) (body : Core.Body) :
    Lean.Elab.TermElabM (Except String String) := do
  let some (typeParameters, signature) := (← declarationsOf package name).findSome? fun
      | .function _ _ typeParameters _ _ signature _ => some (typeParameters, signature)
      | _ => none
    | return .error "the declaration is no function"
  unless typeParameters.isEmpty do return .error "the function takes type parameters"
  let (parameterTypes, resultType) := signature.parametersAndResult
  let (some types, some result) := (Core.TypeTerm.simpleParameters? parameterTypes,
      resultType.simple?)
    | return .error "the signature has no simple type"
  unless types.length == body.parameters.length do
    return .error "the body names other parameters than the signature"
  let some value := (← Lean.getConstInfo name).value? | return .error "the function has no value"
  let interpretation ← interpretationOf package value
  -- The parameter bound last comes first in the context.
  let context : Core.Context := (body.parameters.zip types).reverse
  let typesOf := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
  let values := Lean.mkApp2 (Lean.mkConst ``Core.Context.Denotation) typesOf (Lean.toExpr context)
  -- The meaning applies the definition to the value of every parameter, the first parameter
  -- deepest in the values of the context.
  let meaning ← Lean.Meta.withLocalDeclD `values values fun bound ↦ do
    let arguments := (List.range types.length).map fun index ↦
      Lean.mkProj ``Prod 0 ((List.range (types.length - 1 - index)).foldl
        (fun projected _ ↦ Lean.mkProj ``Prod 1 projected) bound)
    Lean.Meta.mkLambdaFVars #[bound] (Lean.mkAppN (Lean.mkConst name) arguments.toArray)
  let term := Lean.toExpr body.term
  let simple := Lean.mkConst ``Core.SimpleType
  let meaningType := Lean.mkForall `values .default values
    (Lean.mkApp2 (Lean.mkConst ``Core.SimpleType.Denotation) typesOf (Lean.toExpr result))
  let covered := Lean.mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp (Lean.mkConst ``Core.Term.covered) term) (Lean.mkConst ``Bool.true)
  let denotation := Lean.mkApp4 (Lean.mkConst ``Core.Term.denote) interpretation
    (Lean.toExpr context) term (Lean.toExpr result)
  let denotedType ← Lean.Meta.mkEq denotation (← Lean.Meta.mkSome meaningType meaning)
  let denotedValue ← Lean.Meta.mkEqRefl denotation
  Lean.Meta.withLetDecl `interpretation (Lean.mkConst ``Core.Interpretation) interpretation
      fun interpretationVariable ↦
    Lean.Meta.withLetDecl `term (Lean.mkConst ``Core.Term) term fun termVariable ↦
    Lean.Meta.withLetDecl `context (Lean.mkConst ``Core.Context) (Lean.toExpr context)
      fun contextVariable ↦
    Lean.Meta.withLetDecl `type simple (Lean.toExpr result) fun typeVariable ↦
    Lean.Meta.withLetDecl `meaning meaningType meaning fun meaningVariable ↦
    Lean.Meta.withLetDecl `proved (Lean.mkApp (Lean.mkConst ``List [0])
      (Lean.mkConst ``Core.Primitive)) (Lean.toExpr provedPrimitives) fun provedVariable ↦
    Lean.Meta.withLetDecl `covered covered
      (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
        (Lean.mkApp (Lean.mkConst ``Core.Term.covered) term)) fun coveredVariable ↦
    Lean.Meta.withLetDecl `denoted denotedType denotedValue fun denotedVariable ↦ do
      let statement ← `(∀ (host : JavaScript.Host)
          (representation : Certificate.Representation interpretation)
          (lowering : Effect.TermContext), lowering.readers = [] →
        ∀ (body : TypeScript.Body), Effect.lowerBody lowering term = .ok body →
        ∀ (environment : JavaScript.Environment),
        (∀ primitive ∈ term.primitives, primitive ∉ proved →
          Certificate.Assumption host representation primitive) →
        (∀ global ∈ term.globals, ∀ scope : JavaScript.Environment,
          (∀ entry ∈ scope, entry.1 ∈ term.boundNames) →
            Certificate.Global host representation lowering (scope ++ environment) global) →
        (∀ reference interpreted, interpretation.structure? reference = some interpreted →
          ∀ scope : JavaScript.Environment, (∀ entry ∈ scope, entry.1 ∈ term.boundNames) →
            Certificate.Structure host representation lowering (scope ++ environment) reference
              interpreted) →
        ∀ values, Certificate.RepresentsContext host representation environment context values →
          Certificate.Computes host representation environment (Effect.expressionOf body) type
            (meaning values))
      let proof ← `(fun host representation _ readers _ lowered _ assumed named structured _
          represented ↦ Certificate.computes_of_lowerBody host representation readers covered
            lowered (fun primitive member ↦ by
              by_cases isProved : primitive ∈ proved
              · simp only [proved, List.mem_cons, List.not_mem_nil, or_false] at isProved
                rcases isProved with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                exacts [Certificate.assumption_booleanTrue host representation,
                  Certificate.assumption_booleanFalse host representation,
                  Certificate.assumption_booleanAnd host representation,
                  Certificate.assumption_booleanNot host representation,
                  Certificate.assumption_naturalLessEqual host representation,
                  Certificate.assumption_characterEquals host representation,
                  Certificate.assumption_characterNotEquals host representation]
              · exact assumed primitive member isProved)
            named structured represented denoted)
      let statementExpression ← Lean.Elab.Term.elabType statement
      let proofExpression ← Lean.Elab.Term.elabTermEnsuringType proof (some statementExpression)
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let fixed := #[interpretationVariable, termVariable, contextVariable, typeVariable,
        meaningVariable, provedVariable, coveredVariable, denotedVariable]
      let type ← Lean.instantiateMVars (← Lean.Meta.mkLetFVars fixed statementExpression)
      let value ← Lean.instantiateMVars (← Lean.Meta.mkLetFVars fixed proofExpression)
      let declaration := Lean.Declaration.thmDecl
        { name := `certificate, levelParams := [], type, value }
      let options ← Lean.getOptions
      return match (← Lean.getEnv).addDeclCore (Lean.Core.getMaxHeartbeats options).toUSize
          (Lean.maxRecDepth.get options).toUSize declaration none with
        | .ok _ =>
          let assumed := (body.term.primitives.eraseDups.filter
            (!provedPrimitives.contains ·)).map (·.word)
          let named := body.term.globals.eraseDups.map fun (reference, arity) ↦
            s!"{reference.declaration}/{arity}"
          .ok s!"certified by the assumptions {assumed} and the declarations {named}"
        | .error _ => .error "the kernel refuses the certificate"

end

/--
info: [("Falkara.Presentation.Tristimulus.add", "certified by the assumptions [rationalAdd] and the declarations []"),
  ("Falkara.Presentation.Tristimulus.scale", "certified by the assumptions [rationalMultiply] and the declarations []"),
  ("Falkara.Presentation.Chromaticity.z",
    "certified by the assumptions [rationalSubtract, rationalLiteral] and the declarations []"),
  ("Falkara.Presentation.Chromaticity.ofTristimulus",
    "certified by the assumptions [optionMap₂, rationalDivide, rationalAdd] and the declarations []"),
  ("Falkara.Cli.isPortableFilenameCharacter",
    "certified by the assumptions [arrayContains] and the declarations [Falkara.Cli.portableFilenameCharacters/0]"),
  ("Falkara.Cli.isPortableFilename",
    "certified by the assumptions [stringCharacters, arrayLength, arrayEvery] and the declarations [Falkara.Cli.maximumFilenameLength/0, Falkara.Cli.isPortableFilenameCharacter/1]"),
  ("Falkara.Cli.hasLeadingHyphenMinus",
    "certified by the assumptions [optionAny, arrayHead, stringCharacters] and the declarations []"),
  ("Falkara.Cli.hasTrailingPeriod",
    "certified by the assumptions [optionAny, arrayLast, stringCharacters] and the declarations []"),
  ("Falkara.Cli.isReservedName",
    "certified by the assumptions [arrayContains, stringOfCharacters, arrayMap, characterToUpper, arrayTakeWhile, stringCharacters] and the declarations [Falkara.Cli.reservedNames/0]"),
  ("Falkara.Cli.isFilename",
    "certified by the assumptions [] and the declarations [Falkara.Cli.isPortableFilename/1, Falkara.Cli.hasLeadingHyphenMinus/1, Falkara.Cli.hasTrailingPeriod/1, Falkara.Cli.isReservedName/1]")]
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
  names.mapM fun (package, name) ↦ do
    match ← bodyOf context package name with
    | .error _ => return (name.toString, "the body has no term of the core")
    | .ok body =>
      return (name.toString, match ← Lean.withoutModifyingEnv (certificateOf package name body) with
        | .ok result | .error result => result)
