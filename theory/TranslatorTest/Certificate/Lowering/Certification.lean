module

public meta import Certificate.Assumption
public meta import Certificate.Lowering.Fragment
public meta import Lean.Elab.Term
public meta import TranslatorTest.RoundTrip.Denotation
meta import Translator.Lean.Reify.Declaration
public meta import Translator.Target.Effect.Module
public meta import Translator.Target.Effect.Shape
import Certificate.Implementation

/-!
# Certification

The module defines the check that the kernel of Lean accepts the theorem that the certificate of
the declaration gives for a function of the theory that the translator writes, and the summary of
the assumptions and the declarations that the theorem rests on.

## Implementation Notes

The theorem instantiates the certificate at the body and the signature of the function, the
interpretation under which the function of its parameters that the body is means the
definition it was read from, as the round trip gives it, and the semantic types of the parameters
and of the result. The kernel of Lean reduces every decidable side condition by {lit}`rfl`: that
the body lies in the covered fragment, binds no name that a declaration or constructor may read in
its module, satisfies the calling-form checks for {name}`Translator.Effect.formOf` and
{name}`Translator.Effect.isUnitParameters`, means the definition, and builds no bundled
structure with a field {lit}`pipe`.
The check adds the theorem to no environment, so a condition that fails is a type error of the
kernel.

The assumptions of the rules whose templates are operators or literals of JavaScript are theorems
of the certificate, so the theorem discharges them by those theorems and rests on the rest alone. A
body that applies a primitive that the meaning of the core leaves out, whose assumption holds of
no signature, is left out, as the theorem would hold of it for no reason.
-/

open Translator Translator.Lean

public meta section

/-- Gives the primitives whose assumptions the certificate proves in the model of JavaScript. -/
abbrev provedPrimitives : List Core.Primitive := Certificate.provedPrimitives

/-- Gives the primitives that the meaning of the core leaves out, whose assumption holds of no
signature. -/
def unstatedPrimitives : List Core.Primitive :=
  [.sequenceDestruct]

/-- Checks that the Lean kernel accepts a theorem expression quantified over {lit}`quantified`. -/
def kernelAccepts (quantified : Array Lean.Expr) (proof : Lean.Expr) : Lean.MetaM Bool := do
  let value ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars quantified proof)
  let type ← Lean.instantiateMVars (← Lean.Meta.inferType value)
  let declaration := Lean.Declaration.thmDecl
    { name := `certificate, levelParams := [], type, value }
  let options := Lean.maxHeartbeats.set (← Lean.getOptions) 0
  return (← Lean.getEnv).addDeclCore (Lean.Core.getMaxHeartbeats options).toUSize
    (Lean.maxRecDepth.get options).toUSize declaration none matches .ok _

/-- Summarizes the unproved assumptions, the referenced declarations, and the primitive constructors
of the bundled structures of a list that a certified body builds. -/
def certificateSummary (declared : String) (body : Core.Body)
    (bundles : List Core.Reference := []) : String :=
  let assumed :=
    ((body.lambda.primitives.flatMap Certificate.grounds).eraseDups.filter
      (!provedPrimitives.contains ·)).map (·.word)
  let named := body.lambda.globals.eraseDups.map fun
    | (reference, none) => s!"{reference.declaration}/0"
    | (reference, some 0) => s!"{reference.declaration}()"
    | (reference, some arity) => s!"{reference.declaration}/{arity}"
  let built := (body.lambda.collect (fun _ sub ↦ match sub with
    | .construct reference .. => if bundles.contains reference then [reference.declaration] else []
    | _ => []) []).eraseDups
  let certified :=
    s!"certified as {declared} by the assumptions {assumed} and the declarations {named}"
  if built.isEmpty then certified
  else s!"{certified}, building by the primitive constructors {built}"

/-- Certifies a function with a body and a signature via
{name}`Translator.Certificate.certifies_of_implementationOf`, discharging {name}`Effect.formOf`,
{name}`Effect.isUnitParameters`, {name}`Core.Term.covered`, {name}`Core.Term.captureFree`,
{name}`Core.Term.denote`, and that no bundled structure has a field {lit}`pipe` inside the kernel
of Lean. -/
def certify (quantified : Array Lean.Expr) (interpretation : Lean.Expr) (body : Core.Body)
    (signature : Core.TypeTerm) (types : List Core.SemanticType) (result : Core.SemanticType)
    (meaning : Lean.Expr) (module : Lean.Name)
    (bundles : List Core.Reference := []) :
    Lean.Elab.TermElabM (Except String String) := do
  if body.lambda.primitives.any unstatedPrimitives.contains then
    return .error "the body applies a primitive whose assumption the certificate does not state"
  let form := Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2
  let streamed : Option (Bool × Core.SemanticType) := match types.getLast? with
    | some (.stream item) => some (true, item)
    | some (.sequence item) => some (false, item)
    | _ => none
  if form == .pipeable && streamed.isNone then
    return .error "a stream pipes into the function at a parameter of another semantic type"
  let bodyExpr := Lean.toExpr body
  let sigExpr := Lean.toExpr signature
  let typesExpr := Lean.toExpr types
  let resultExpr := Lean.toExpr result
  let writtenExpr := Lean.toExpr module
  let termExpr := Lean.mkApp (Lean.mkConst ``Core.Body.lambda) bodyExpr
  let type := Core.SemanticType.ofParameters types result
  let reflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  let typed ← Lean.Meta.mkEqRefl (Lean.toExpr types.length)
  let denotation := Lean.mkApp4 (Lean.mkConst ``Core.Term.denote) interpretation
    (Lean.toExpr ([] : Core.Context)) termExpr (Lean.toExpr type)
  let proof := Lean.mkAppN (Lean.mkConst ``Certificate.certifies_of_implementationOf)
    #[interpretation, bodyExpr, sigExpr, typesExpr, resultExpr, meaning, writtenExpr,
      reflTrue, reflTrue, reflTrue, reflTrue, reflTrue, typed, ← Lean.Meta.mkEqRefl denotation,
      reflTrue]
  let declared := match form with
    | .plain => "an arrow function"
    | .dual => "a dual function with and without the first argument"
    | .pipeable => "a function that a stream pipes into with and without the stream"
  let certified := certificateSummary declared body bundles
  if ← kernelAccepts quantified proof then return .ok certified
  return .error "the kernel refuses the certificate"

/-- Certifies a palette operation lowered as a plain arrow function via
{name}`Translator.Certificate.certifies_of_lowerBody`, matching {lit}`Palette.Operation`. -/
def certifyPalette (interpretation : Lean.Expr) (body : Core.Body) (types : List Core.SemanticType)
    (result : Core.SemanticType) (meaning : Lean.Expr) : Lean.MetaM (Except String String) := do
  if body.lambda.primitives.any unstatedPrimitives.contains then
    return .error "the body applies a primitive whose assumption the certificate does not state"
  let bodyExpr := Lean.toExpr body
  let typesExpr := Lean.toExpr types
  let resultExpr := Lean.toExpr result
  let termExpr := Lean.mkApp (Lean.mkConst ``Core.Body.lambda) bodyExpr
  let reflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  let denotation := Lean.mkApp4 (Lean.mkConst ``Core.Term.denote) interpretation
    (Lean.toExpr ([] : Core.Context)) termExpr
    (Lean.toExpr (Core.SemanticType.ofParameters types result))
  let proof := Lean.mkAppN (Lean.mkConst ``Certificate.certifies_of_lowerBody)
    #[interpretation, bodyExpr, typesExpr, resultExpr, meaning, reflTrue, reflTrue, reflTrue,
      ← Lean.Meta.mkEqRefl denotation, reflTrue]
  if ← kernelAccepts #[] proof then
    return .ok (certificateSummary "an arrow function" body)
  return .error "the kernel refuses the certificate"

/-- Prepares all exported functions together in their source module. Inlining looks up function
bodies alone, so values outside those bodies need no kernel reduction for this certificate. -/
def preparedModulesOf (package : Lean.Name) :
    Lean.MetaM (List (Core.Module Core.TypeTerm Core.Argument Core.Schema)) :=
  withTheReader Lean.Core.Context ({ · with maxHeartbeats := 0 }) do
    let environment ← Lean.getEnv
    let modules := environment.header.moduleNames.toList.filter package.isPrefixOf
    let withFunctions ← modules.filterM fun module ↦
      (Source.moduleOf environment module).declarations.anyM fun name ↦
        return (← kindOf name) matches .function
    withFunctions.mapM fun module ↦ do
      let core ← implementedModuleOf package module (· matches .function)
      let context : Effect.Context := { theory := package, mainModule := module, channels := false }
      return Effect.preparedModuleOf context core

/-- Certifies every prepared function declaration across packages from their single
{name}`Effect.preparedModuleOf` seam, keeping non-identity before identity for each declaration. -/
def certifyPackages (packages : List Lean.Name) : Lean.Elab.TermElabM (List (String × String)) :=
  packages.flatMapM fun package ↦ do
    let bundles ← bundlesOf package
    let modules ← preparedModulesOf package
    modules.flatMapM fun module ↦ do
      let functions := module.declarations.filterMap fun
        | .function reference _ _ _ monad signature (some body) =>
          some (reference, monad, signature, body)
        | _ => none
      let ordered := (functions.map (·.1.declaration)).eraseDups.flatMap fun name ↦
        let matching := functions.filter (·.1.declaration == name)
        matching.filter (·.2.1 != some .identity) ++ matching.filter (·.2.1 == some .identity)
      ordered.mapM fun (reference, monad, signature, body) ↦ Lean.withCurrHeartbeats do
        let atIdentity := monad == some .identity
        let label := if atIdentity then s!"{reference.declaration} at the identity monad"
          else reference.declaration.toString
        let outcome ← Lean.withoutModifyingEnv do
          withStatement (prepared := some (monad, signature)) bundles package
            reference.declaration body atIdentity
            fun quantified interpretation type meaning ↦ do
              let (types, result) := match body.parameters.length, type with
                | 0, rest => ([], rest)
                | _, .function domains codomain => (domains.toList, codomain)
                | _, rest => ([], rest)
              let typesOf := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
              let values := Lean.mkApp2 (Lean.mkConst ``Core.Context.Denotation) typesOf
                (Lean.toExpr ([] : Core.Context))
              certify quantified interpretation body signature types result
                (Lean.mkLambda `values .default values meaning) reference.module
                (bundles.map (·.1))
        return (label, match outcome with | .ok result | .error result => result)

end
