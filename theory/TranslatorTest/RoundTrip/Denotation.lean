module

public meta import Lean.Elab.Term
public meta import TranslatorTest.RoundTrip.Call
meta import Lean.Elab.Tactic
meta import Lean.Parser.Term

/-!
# Denotation

The module defines how the body of a function or the action of an instance closes by its
denotation against the definition that the reading reads it from, at the statement that the body
means the definition, by {tactic}`rfl` or by the congruence of the unfold that both apply.
-/

open Translator Translator.Lean

public meta section

/-- Tries to prove a target proposition by running a tactic script, returning the proof if no goals
remain. -/
def tryProveByTactic (target : Lean.Expr) (tacticSource : String) :
    Lean.Elab.TermElabM (Option Lean.Expr) := do
  let .ok tactic := Lean.Parser.runParserCategory (← Lean.getEnv) `tactic tacticSource
    | return none
  let goal ← Lean.Meta.mkFreshExprMVar target
  let remaining ← try Lean.Elab.Tactic.run goal.mvarId! (Lean.Elab.Tactic.evalTactic tactic)
    catch _ => pure [goal.mvarId!]
  if remaining.isEmpty then return some (← Lean.instantiateMVars goal) else return none

/-- Tries to prove {lit}`reduced = someMeaning` by unfolding {lit}`declaration` and applying
{name}`Option.map_id'`. -/
def closeDenotationEq (declaration : Lean.Name) (reduced someMeaning : Lean.Expr) :
    Lean.Elab.TermElabM (Option Lean.Expr) := do
  tryProveByTactic (← Lean.Meta.mkEq reduced someMeaning)
    s!"(apply congrArg some; funext; simp only [Translator.Core.Primitive.denote]; \
      delta {declaration}; congr 1; funext current; exact Option.map_id')"

/-- Gives how a body closes by its denotation under an interpretation at a semantic type against a
meaning, for every value of the variables of a list: {tactic}`rfl` where the kernel of Lean accepts
the theorem that the body means the meaning by definition alone, a congruence where the kernel
accepts the proof that the congruence of the unfold that both apply, unfolded from a declaration,
gives, and the reason otherwise, or the reason why the denotation does not cover the body. -/
def closeByDenotation (declaration : Lean.Name) (quantified : Array Lean.Expr)
    (interpretation : Lean.Expr) (body : Core.Body) (type : Core.SemanticType)
    (meaning : Lean.Expr) : Lean.Elab.TermElabM (Except String String) := do
  let environment ← Lean.getEnv
  let types := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
  let denotation := Lean.mkApp3 (Lean.mkConst ``Core.Body.denote) interpretation
    (Lean.toExpr body) (Lean.toExpr type)
  let .ok reduced := Lean.Kernel.whnf environment (← Lean.getLCtx) denotation
    | return .error "the body does not reduce"
  unless reduced.isAppOfArity ``Option.some 2 do
    return .error "the body lies outside the fragment"
  -- The theorem that the body means the meaning, which the kernel checks by definition alone.
  let some_ := fun (value : Lean.Expr) ↦ Lean.mkApp2 (Lean.mkConst ``Option.some [.zero])
    (Lean.mkApp2 (Lean.mkConst ``Core.SemanticType.Denotation) types (Lean.toExpr type)) value
  let statement ← Lean.Meta.mkEq denotation (some_ meaning)
  -- The kernel compares the two values as long as it takes.
  let options := Lean.maxHeartbeats.set (← Lean.getOptions) 0
  let check := fun (proof : Lean.Expr) ↦ do
    let theorem_ := Lean.Declaration.thmDecl
      { name := `denotation, levelParams := [],
        type := ← Lean.instantiateMVars (← Lean.Meta.mkForallFVars quantified statement),
        value := ← Lean.instantiateMVars (← Lean.Meta.mkLambdaFVars quantified proof) }
    return (environment.addDeclCore (Lean.Core.getMaxHeartbeats options).toUSize
      (Lean.maxRecDepth.get options).toUSize theorem_ none) matches .ok _
  if ← check (← Lean.Meta.mkEqRefl denotation) then return .ok "rfl by the denotation"
  -- The two values at the parameters, as the unfold that they apply is closed by its congruence,
  -- stated of the meaning that the kernel reduces the denotation to.
  let some proof ← closeDenotationEq declaration reduced (some_ meaning)
    | return .ok "the denotation differs"
  return .ok (if ← check proof then "a congruence by the denotation" else "the denotation differs")

/-- Runs a computation on the parts of the statement that the body of a function of a package means
its definition, at the monad of the function or at the identity monad: the variables of the
statement, every type parameter and carrier of the function and its monad and the instances on it
where the monad is a parameter, the interpretation, the semantic type of the signature, and the
definition as the function of the values of that type, or gives the reason why the statement has
no such parts. -/
def withStatement (bundles : List (Core.Reference × List (Core.TypeParameter Core.Argument) ×
      List (Core.Field Core.TypeTerm)))
    (package name : Lean.Name) (body : Core.Body) (atIdentity : Bool)
    (computation : Array Lean.Expr → Lean.Expr → Core.SemanticType → Lean.Expr →
      Lean.Elab.TermElabM (Except String String)) :
    Lean.Elab.TermElabM (Except String String) := do
  let context ← contextOf package
  let functions := (← declarationsOf package name).filterMap fun
    | .function _ _ _ _ monad signature _ => some (monad, signature)
    | _ => none
  let some (monad, signature) := functions.find? fun (monad, _) ↦
      (monad == some .identity) == atIdentity
    | return .error "the function has no declaration at the monad"
  let reading : Core.TypeReading := match monad with
    | some (.parameter parameter) => { monads := [parameter] }
    | some (.computation ..) => { computation := context.effect }
    | _ => {}
  let some type := signature.semanticSignature? reading bundles
    | return .error "the signature has no semantic type"
  let information ← Lean.getConstInfo name
  let some value := information.value? | return .error "the function has no value"
  let environment ← Lean.getEnv
  -- The definition at the lowest universe.
  let levels := information.levelParams.map fun _ ↦ Lean.Level.zero
  Lean.Meta.forallTelescope (information.type.instantiateLevelParams information.levelParams levels)
    fun binders _ ↦ do
  let explicit ← binders.filterM fun binder ↦ return (← binder.fvarId!.getBinderInfo).isExplicit
  unless explicit.size == body.parameters.length do
    return .error "the body names other parameters than the definition"
  let monadBinder ← binders.findM? fun binder ↦ do
    return isTypeConstructorType (← Lean.Meta.inferType binder)
  -- At the identity monad, the monad is `Id` and every instance on it the instance of `Id`.
  let mut fixed : Array Lean.Expr := #[]
  let mut fixedValues : Array Lean.Expr := #[]
  if let (true, some monadBinder) := (atIdentity, monadBinder) then
    fixed := #[monadBinder]
    fixedValues := #[Lean.mkConst ``Id [0]]
    for binder in binders do
      let binderType ← Lean.Meta.inferType binder
      if (← binder.fvarId!.getBinderInfo).isInstImplicit && monadBinder.occurs binderType then
        let some found ← Lean.Meta.synthInstance? (binderType.replaceFVars fixed fixedValues)
          | return .error "Lean synthesizes no instance on the identity monad"
        fixed := fixed.push binder
        fixedValues := fixedValues.push found
  let bound := binders.filter fun binder ↦ !explicit.contains binder && !fixed.contains binder
  -- Every type parameter by the name of the signature.
  let typeParameters ← bound.toList.filterMapM fun binder ↦ do
    unless (← Lean.Meta.inferType binder).isType do return none
    let binderName ← binderNameOf binder
    return some ((Falkara.ExportTypeScript.nameOf? environment name (.mkSimple binderName)).getD
      binderName, binder)
  -- The carrier of every bundled parameter by the name of the signature, with the parameter and
  -- the field whose value it is.
  let carriers := (← carriersOf explicit.toList).filterMap fun
    | (.proj _ field (.fvar parameter), carrier) =>
      (explicit.findIdx? (· == .fvar parameter)).map ((·, field, carrier))
    | _ => none
  Lean.Meta.withLocalDeclsDND (carriers.map fun (_, _, carrier) ↦
      (Lean.Name.mkSimple carrier, Lean.mkSort .one)).toArray fun carrierTypes ↦ do
  let carrierOf := fun (index field : Nat) ↦
    (carriers.zip carrierTypes.toList).findSome? fun ((parameter, carrierField, _), carrier) ↦
      if parameter == index && carrierField == field then some carrier else none
  let monadValue := if atIdentity then Lean.mkConst ``Id [0] else
    monadBinder.getD (Lean.mkConst ``Id [0])
  let leading := binders.filter (!explicit.contains ·) |>.map fun binder ↦
    (fixed.findIdx? (· == binder)).map (fixedValues[·]!) |>.getD binder
  let parameters := typeParameters ++ (carriers.zip carrierTypes.toList).map
    fun ((_, _, carrier), fvar) ↦ (carrier, fvar)
  -- Every function of the theory that the definition calls at type parameters, at the instance of
  -- the call, where every bundled parameter is the structure of its carrier.
  let calls ← try
      let opened := (value.instantiateLevelParams information.levelParams levels).beta leading
      Lean.Meta.lambdaBoundedTelescope opened explicit.size fun opening inner ↦ do
        let substitutes ← opening.zipIdx.mapM fun (parameter, index) ↦ do
          let parameterType ← Lean.Meta.whnfR (← Lean.Meta.inferType parameter)
          let some structureName ← bundledOf parameterType | return parameter
          let arguments ← (Lean.getStructureFields environment structureName).zipIdx.mapM
            fun (field, fieldIndex) ↦ do
              match carrierOf index fieldIndex with
              | some carrier => return carrier
              | none => Lean.Meta.mkProjection parameter field
          return Lean.mkAppN (Lean.mkConst (Lean.getStructureCtor environment structureName).name
            parameterType.getAppFn.constLevels!) (parameterType.getAppArgs ++ arguments)
        let calls ← callsOf package name (inner.replaceFVars opening substitutes)
        let named := fun (expression : Lean.Expr) ↦
          expression.hasAnyFVar fun free ↦ opening.contains (.fvar free)
        if calls.any fun (_, arguments, callCarriers) ↦
            arguments.any named || callCarriers.any (named ·.2.2) then
          Lean.throwError "a call names a parameter of the definition"
        pure (Except.ok calls)
    catch failure => pure (.error (← failure.toMessageData.toString))
  let calls ← match calls with
    | .ok calls => pure calls
    | .error reason => return .error reason
  let interpretation ← try
      pure (Except.ok (← interpretationOf package value parameters monadValue
        (bundles.map fun (reference, _, fields) ↦ (reference, fields.map (·.name)))
        fun types ↦ calls.mapM fun (callee, arguments, callCarriers) ↦
          calleeEntryOf bundles package parameters types callee arguments callCarriers))
    catch failure => pure (.error (← failure.toMessageData.toString))
  let interpretation ← match interpretation with
    | .ok interpretation => pure interpretation
    | .error reason => return .error reason
  let types := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
  let domains := match body.parameters.length, type with
    | 0, _ => []
    | _, .function domains _ => domains.toList
    | _, _ => []
  unless domains.length == body.parameters.length do
    return .error "the signature takes other parameters than the body"
  let meaning ← recordFunctionOf types (Lean.mkAppN (Lean.mkConst name levels) leading)
    domains carrierOf
  computation (bound ++ carrierTypes) interpretation type meaning

/-- Gives how the body of a function of a package closes against its definition by the denotation
of the body, at the monad of the function or at the identity monad: {tactic}`rfl` where the kernel
of Lean accepts that the body means the definition at the semantic type of its signature, for every
type of Lean of every type parameter and of the carrier of every bundled structure that it takes,
and for every lawful monad where its monad is a parameter, a congruence where the kernel accepts the
proof that the congruence of the unfold that both apply gives, and the reason otherwise, or the
reason why the denotation does not cover the body. -/
def denotationOf (bundles : List (Core.Reference × List (Core.TypeParameter Core.Argument) ×
      List (Core.Field Core.TypeTerm)))
    (package name : Lean.Name) (body : Core.Body) (atIdentity : Bool) :
    Lean.Elab.TermElabM (Except String String) :=
  withStatement bundles package name body atIdentity (closeByDenotation name · · body)

/-- Gives how the action of the instance of a functor of a package closes against the right side of
the equation of the functor by the denotation of its body, as {name}`denotationOf` closes a
function: the action means the function of the morphism and the value to the right side, at the
semantic type of the function from the morphism of the type that the functor maps to the type that
it maps it to, to the function from the object at the one to the object at the other, for every
type of Lean of every other variable of the equation. -/
def instanceDenotationOf (package functor : Lean.Name) (body : Core.Body) :
    Lean.Elab.TermElabM (Except String String) := do
  let environment ← Lean.getEnv
  let some equation := Falkara.Translation.instanceEquationOf? environment functor
    | return .error "the functor has no equation"
  let some object := (← declarationsOf package functor).findSome? fun
      | .lambda _ _ _ object | .curried _ _ _ _ object _ => some object
      | _ => none
    | return .error "the functor has no object"
  let information ← Lean.getConstInfo equation
  let levels := information.levelParams.map fun _ ↦ Lean.Level.zero
  Lean.Meta.forallTelescope (information.type.instantiateLevelParams information.levelParams levels)
    fun binders statement ↦ do
  let some (_, _, right) := statement.eq? | return .error "the equation is no equality"
  let #[morphism, value] := binders.extract (binders.size - 2)
    | return .error "the equation takes no morphism"
  let bound := binders.extract 0 (binders.size - 2)
  let parameters ← bound.toList.filterMapM fun binder ↦ do
    unless (← Lean.Meta.inferType binder).isType do return none
    return some (← binderNameOf binder, binder)
  let morphismArguments := (← Lean.Meta.inferType morphism).getAppArgs
  let some (domain, _) := parameters.find? (·.2 == morphismArguments[2]!)
    | return .error "the morphism has no domain among the variables"
  let some (codomain, _) := parameters.find? (·.2 == morphismArguments[3]!)
    | return .error "the morphism has no codomain among the variables"
  let (some objectAtDomain, some objectAtCodomain) :=
      (object.semantic? { target := some (.parameter domain) },
        object.semantic? { target := some (.parameter codomain) })
    | return .error "the object has no semantic type"
  let type := Core.SemanticType.binary (.morphism (.parameter domain) (.parameter codomain))
    objectAtDomain objectAtCodomain
  -- The monad of a functor of computations is the functor at its other variables.
  let monad := if object matches .computation .. then
      Lean.mkAppN (Lean.mkConst functor levels) ((parameters.filter fun (name, _) ↦
        name != domain && name != codomain).map (·.2)).toArray
    else Lean.mkConst ``Id [0]
  let interpretation ← interpretationOf package right parameters monad
  closeByDenotation functor bound interpretation body type
    (← Lean.Meta.mkLambdaFVars #[morphism, value] right)

end
