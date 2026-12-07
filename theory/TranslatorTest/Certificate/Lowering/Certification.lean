module

public meta import Certificate.Bundle
public meta import Lean.Elab.Term
public meta import TranslatorTest.RoundTrip.Denotation
meta import Palette.Operations
meta import Translator.Fresh
meta import Translator.Lean.Reify.Declaration
public meta import Translator.Target.Effect.Module
public meta import Translator.Target.Effect.Shape
meta import TypeScript.Print
import Certificate.Implementation

/-!
# Certification

The module defines the check that the kernel of Lean accepts the theorem that the certificate of
the declaration gives for a function of the theory that the translator writes, and the summary of
the assumptions and the declarations that the theorem rests on.

## Implementation Notes

The theorem instantiates the certificate at the body and the signature of the function, the
interpretation under which the function of its parameters that the body is means the definition
it was read from, as the round trip gives it, and the semantic types of the parameters and of the
result, and closes the conditions of the certificate that the body fixes, that the function of its
parameters lies in the covered fragment, that it binds no name that the expression of a declaration
or a constructor may read in its module, that it means the definition, and that no bundled
structure has a field {lit}`pipe`, which the object of its primitive constructor holds after the
fields, by the kernel of Lean,
which reduces them by definition, as the round trip closes the meaning of the body, or, where the
two steps of an unfold differ by the eta rule of pairs within an option, by the congruence by which
the round trip closes it. The kernel of Lean does not reduce the equality of two types of the core,
which the form of the declaration compares, so the theorem takes the form as the translator
computes it, the semantic type of the last parameter, a stream or a sequence, where a stream pipes
into the function, and the semantic type of the parameter that a pipe gives apart from those of the
rest. The check adds the theorem to no environment, so a condition that fails is a type error of
the kernel.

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
  [.streamZip, .sequenceDestruct, .computationFail]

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
    (meaning : Lean.Expr) (module : Lean.Name) (declaration : Option Lean.Name := none)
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
  let typesOf := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
  let values := Lean.mkApp2 (Lean.mkConst ``Core.Context.Denotation) typesOf
    (Lean.toExpr ([] : Core.Context))
  let type := Core.SemanticType.ofParameters types result
  let meaningType := Lean.mkForall `values .default values
    (Lean.mkApp2 (Lean.mkConst ``Core.SemanticType.Denotation) typesOf (Lean.toExpr type))
  let covered := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp2 (Lean.mkConst ``Core.Term.covered) termExpr (Lean.mkConst ``Bool.true))
  let free := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp3 (Lean.mkConst ``Core.Term.captureFree) interpretation
      (Lean.toExpr (some module)) termExpr)
  let paramsAndResult := Lean.mkApp (Lean.mkConst ``Core.TypeTerm.parametersAndResult) sigExpr
  let paramsExpr ← Lean.Meta.mkAppM ``Prod.fst #[paramsAndResult]
  let resExpr ← Lean.Meta.mkAppM ``Prod.snd #[paramsAndResult]
  let formExpr := Lean.mkApp2 (Lean.mkConst ``Effect.formOf) paramsExpr resExpr
  let dualEq ← Lean.Meta.mkEq formExpr (Lean.mkConst ``Effect.FunctionForm.dual)
  let dualFree ← Lean.Meta.withLocalDeclD `isDual dualEq fun h ↦ do
    if form == .dual then
      let body ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false)
      Lean.Meta.mkLambdaFVars #[h] body
    else
      let reads := Lean.mkApp3 (Lean.mkConst ``Core.Term.readNames) interpretation
        (Lean.toExpr (some module)) termExpr
      let containsArgs ← Lean.Meta.mkAppM ``List.contains #[reads, Lean.toExpr "args"]
      let target ← Lean.Meta.mkEq containsArgs (Lean.mkConst ``Bool.false)
      let ne ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false)
      let body := Lean.mkApp5 (Lean.mkConst ``Certificate.of_form_ne) formExpr
        (Lean.mkConst ``Effect.FunctionForm.dual) target ne h
      Lean.Meta.mkLambdaFVars #[h] body
  let pipeEq ← Lean.Meta.mkEq formExpr (Lean.mkConst ``Effect.FunctionForm.pipeable)
  let lastExpr ← Lean.Meta.mkAppM ``List.getLast? #[typesExpr]
  let mkLastEq := fun (ctor : Lean.Name) (it : Lean.Expr) ↦ do
    Lean.Meta.mkEq lastExpr (← Lean.Meta.mkAppM ``Option.some #[Lean.mkApp (Lean.mkConst ctor) it])
  let streamPred ← Lean.Meta.withLocalDeclD `item (Lean.mkConst ``Core.SemanticType) fun it ↦ do
    let l ← mkLastEq ``Core.SemanticType.stream it
    let r ← mkLastEq ``Core.SemanticType.sequence it
    Lean.Meta.mkLambdaFVars #[it] (Lean.mkApp2 (Lean.mkConst ``Or) l r)
  let streamedProof ← Lean.Meta.withLocalDeclD `isPipeable pipeEq fun h ↦ do
    match form, streamed with
    | .pipeable, some (isStream, item) =>
      let itemExpr := Lean.toExpr item
      let streamEq ← mkLastEq ``Core.SemanticType.stream itemExpr
      let seqEq ← mkLastEq ``Core.SemanticType.sequence itemExpr
      let reflLast := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1])
        (Lean.mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``Core.SemanticType)) lastExpr
      let disj := Lean.mkApp3 (Lean.mkConst (if isStream then ``Or.inl else ``Or.inr))
        streamEq seqEq reflLast
      let ex := Lean.mkApp4 (Lean.mkConst ``Exists.intro [1]) (Lean.mkConst ``Core.SemanticType)
        streamPred itemExpr disj
      Lean.Meta.mkLambdaFVars #[h] ex
    | _, _ =>
      let target :=
        Lean.mkApp2 (Lean.mkConst ``Exists [1]) (Lean.mkConst ``Core.SemanticType) streamPred
      let ne ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false)
      let body := Lean.mkApp5 (Lean.mkConst ``Certificate.of_form_ne) formExpr
        (Lean.mkConst ``Effect.FunctionForm.pipeable) target ne h
      Lean.Meta.mkLambdaFVars #[h] body
  let isUnitExpr := Lean.mkApp (Lean.mkConst ``Effect.isUnitParameters) paramsExpr
  let unitEq ← Lean.Meta.mkEq isUnitExpr (Lean.mkConst ``Bool.true)
  let unitParam ← Lean.Meta.withLocalDeclD `isUnit unitEq fun h ↦ do
    if Effect.isUnitParameters signature.parametersAndResult.1 then
      Lean.Meta.mkLambdaFVars #[h] (← Lean.Meta.mkEqRefl typesExpr)
    else
      let target ← Lean.Meta.mkEq typesExpr (Lean.toExpr ([Core.SemanticType.unit] : List _))
      let ne ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false)
      let body := Lean.mkApp5 (Lean.mkConst ``Certificate.of_bool_ne) isUnitExpr
        (Lean.mkConst ``Bool.true) target ne h
      Lean.Meta.mkLambdaFVars #[h] body
  let typed ← Lean.Meta.mkEqRefl (Lean.toExpr types.length)
  let denotation := Lean.mkApp4 (Lean.mkConst ``Core.Term.denote) interpretation
    (Lean.toExpr ([] : Core.Context)) termExpr (Lean.toExpr type)
  let accepts := fun (denotedProof : Lean.Expr) ↦ do
    let proof := Lean.mkAppN (Lean.mkConst ``Certificate.certifies_of_implementationOf)
      #[interpretation, bodyExpr, sigExpr, typesExpr, resultExpr, meaning, writtenExpr,
        covered, free, dualFree, streamedProof, unitParam, typed, denotedProof,
        ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)]
    kernelAccepts quantified proof
  let declared := match form with
    | .plain => "an arrow function"
    | .dual => "a dual function with and without the first argument"
    | .pipeable => "a function that a stream pipes into with and without the stream"
  let certified := certificateSummary declared body bundles
  if ← accepts (← Lean.Meta.mkEqRefl denotation) then return .ok certified
  let some declaration := declaration | return .error "the kernel refuses the certificate"
  let .ok reduced := Lean.Kernel.whnf (← Lean.getEnv) (← Lean.getLCtx) denotation
    | return .error "the kernel refuses the certificate"
  let someMeaning ← Lean.Meta.mkSome meaningType meaning
  if let some proof ← closeDenotationEq declaration reduced someMeaning then
    if ← accepts proof then
      return .ok s!"{certified}, its meaning by a congruence"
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
  let covered := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp2 (Lean.mkConst ``Core.Term.covered) termExpr (Lean.mkConst ``Bool.true))
  let free := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp3 (Lean.mkConst ``Core.Term.captureFree) interpretation
      (Lean.toExpr (none : Option Lean.Name)) termExpr)
  let own := Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool)
    (Lean.mkApp2 (Lean.mkConst ``Effect.ownNames) (Lean.toExpr ([] : List String)) termExpr)
  let denotation := Lean.mkApp4 (Lean.mkConst ``Core.Term.denote) interpretation
    (Lean.toExpr ([] : Core.Context)) termExpr
    (Lean.toExpr (Core.SemanticType.ofParameters types result))
  let proof := Lean.mkAppN (Lean.mkConst ``Certificate.certifies_of_lowerBody)
    #[interpretation, bodyExpr, typesExpr, resultExpr, meaning, covered, free, own,
      ← Lean.Meta.mkEqRefl denotation, ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)]
  if ← kernelAccepts #[] proof then
    return .ok (certificateSummary "an arrow function" body)
  return .error "the kernel refuses the certificate"

/-- Gives the prepared modules of the core for every module holding functions in a package, each
simplified and freshened once through {name}`Effect.preparedModuleOf`. -/
def preparedModulesOf (package : Lean.Name) :
    Lean.MetaM (List (Core.Module Core.TypeTerm Core.Argument Core.Schema)) :=
  withTheReader Lean.Core.Context ({ · with maxHeartbeats := 0 }) do
    let environment ← Lean.getEnv
    let modules := environment.header.moduleNames.toList.filter package.isPrefixOf
    let withFunctions ← modules.filterM fun module ↦
      (Source.moduleOf environment module).declarations.anyM fun name ↦
        return (← kindOf name) matches .function
    withFunctions.mapM fun module ↦ do
      let context : Effect.Context := { theory := package, mainModule := module, channels := false }
      return Effect.preparedModuleOf context (← implementedModuleOf package module)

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
          withStatement bundles package reference.declaration body atIdentity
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
                (some reference.declaration) (bundles.map (·.1))
        return (label, match outcome with | .ok result | .error result => result)

end
