module

public meta import TranslatorTest.RoundTrip.Interpretation

/-!
# Call

The module defines the calls that a definition makes of the functions of its package that take type
parameters, each at the instance of the call, and the entry of the interpretation that a call gives
the callee.
-/

open Translator Translator.Lean

public meta section

/-- Gives the entry of the interpretation of a call of a function of a package that takes type
parameters, at the instance that the definition of the caller applies it at, with the arguments of
the call before its explicit parameters and the carrier of every bundled parameter by the index of
the parameter and of the field: its reference, its semantic type at the semantic types of the
arguments and the carriers, and its value as a function of the values of that type. -/
def calleeEntryOf (bundles : List (Core.Reference × List (Core.TypeParameter Core.Argument) ×
      List (Core.Field Core.TypeTerm)))
    (package : Lean.Name) (parameters : List (String × Lean.Expr)) (types : Lean.Expr)
    (callee : Lean.Name) (leading : Array Lean.Expr) (carriers : List (Nat × Nat × Lean.Expr)) :
    Lean.MetaM (Core.Reference × Core.SemanticType × Lean.Expr) := do
  let environment ← Lean.getEnv
  let information ← Lean.getConstInfo callee
  let levels := information.levelParams.map fun _ ↦ Lean.Level.zero
  let atIdentity := leading.contains (Lean.mkConst ``Id [0])
  let some (reading, signature) ← functionAtMonadOf package callee atIdentity
    | Lean.throwError "the callee has no declaration at the monad"
  Lean.Meta.forallTelescope (information.type.instantiateLevelParams information.levelParams levels)
    fun binders _ ↦ do
  let explicit ← binders.filterM fun binder ↦ return (← binder.fvarId!.getBinderInfo).isExplicit
  -- Every type parameter of the callee bound to the semantic type of its argument, and every
  -- carrier to the semantic type of the carrier that the call gives it.
  let arguments ← (binders.filter (!explicit.contains ·)).zip leading |>.toList.filterMapM
    fun (binder, argument) ↦ do
      unless (← Lean.Meta.inferType binder).isType do return none
      let binderName ← binderNameOf binder
      let some type ← semanticOfExpression parameters (fuelOf argument) argument
        | Lean.throwError "a type argument of the callee has no semantic type"
      return some ((Falkara.ExportTypeScript.nameOf? environment callee
        (.mkSimple binderName)).getD binderName, type)
  let carrierNames := (← carriersOf explicit.toList).filterMap fun
    | (.proj _ field (.fvar parameter), carrier) =>
      (explicit.findIdx? (· == .fvar parameter)).map ((·, field, carrier))
    | _ => none
  let carrierTypes ← carrierNames.mapM fun (index, field, carrier) ↦ do
    let some (_, _, expression) := carriers.find? fun (other, otherField, _) ↦
        other == index && otherField == field
      | Lean.throwError "the call gives no carrier"
    let some type ← semanticOfExpression parameters (fuelOf expression) expression
      | Lean.throwError "a carrier of the callee has no semantic type"
    return (carrier, type)
  let some type := signature.semanticSignature?
      { reading with parameters := arguments ++ carrierTypes } bundles
    | Lean.throwError "the signature of the callee has no semantic type"
  let domains := match explicit.size, type with
    | 0, _ => []
    | _, .function domains _ => domains.toList
    | _, _ => []
  let value ← recordFunctionOf types (Lean.mkAppN (Lean.mkConst callee levels) leading) domains
    fun index field ↦ (carriers.find? fun (other, otherField, _) ↦
      other == index && otherField == field).map (·.2.2)
  return (← declarationReferenceOf package callee, type, value)

/-- Gives every application of a constant in an expression, outermost first, without the partial
applications within it. -/
def applicationsOf (constant : Lean.Name) : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, expression =>
    if expression.isAppOf constant then
      expression :: expression.getAppArgs.toList.flatMap (applicationsOf constant fuel)
    else match expression with
      | .app function argument =>
        applicationsOf constant fuel function ++ applicationsOf constant fuel argument
      | .lam _ domain body _ | .forallE _ domain body _ =>
        applicationsOf constant fuel domain ++ applicationsOf constant fuel body
      | .letE _ type value body _ =>
        applicationsOf constant fuel type ++ applicationsOf constant fuel value ++
          applicationsOf constant fuel body
      | .mdata _ inner | .proj _ _ inner => applicationsOf constant fuel inner
      | _ => []

/-- Gives every call of a function of a package that takes type parameters in a value, each once,
with the arguments before its explicit parameters and the carrier of every bundled parameter by the
index of the parameter and of the field, or refuses where a function is called at two instances or
the arguments of a call name a variable that the value binds. -/
def callsOf (package caller : Lean.Name) (value : Lean.Expr) :
    Lean.MetaM (List (Lean.Name × Array Lean.Expr × List (Nat × Nat × Lean.Expr))) := do
  let candidates := (value.foldConsts [] fun constant found ↦
    if package.isPrefixOf constant && constant != caller then constant :: found else found)
  candidates.eraseDups.filterMapM fun callee ↦ do
    unless Falkara.ExportTypeScript.isExported (← Lean.getEnv) callee do return none
    unless (← kindOf callee) matches .function do return none
    let information ← Lean.getConstInfo callee
    let leadingCount ← Lean.Meta.forallTelescope information.type fun binders _ ↦
      binders.foldlM (init := 0) fun count binder ↦ do
        return if (← binder.fvarId!.getBinderInfo).isExplicit then count else count + 1
    if leadingCount == 0 then return none
    let applications := applicationsOf callee (fuelOf value) value
    let instances := (applications.map fun application ↦
      application.getAppArgs.extract 0 leadingCount).eraseDups
    let [leading] := instances | Lean.throwError "the function is called at several instances"
    if leading.any (·.hasLooseBVars) then
      Lean.throwError "the arguments of a call name a variable of the value"
    let some application := applications.head? | return none
    -- The carrier of every bundled argument of the call.
    let explicitArguments := application.getAppArgs.extract leadingCount
    let carriers ← explicitArguments.toList.zipIdx.flatMapM fun (argument, index) ↦ do
      if argument.hasLooseBVars then return []
      let argumentType ← Lean.Meta.whnfR (← Lean.Meta.inferType argument)
      let some structureName ← bundledOf argumentType | return []
      (Lean.getStructureFields (← Lean.getEnv) structureName).toList.zipIdx.filterMapM
        fun (field, fieldIndex) ↦ do
          let projection ← Lean.Meta.mkProjection argument field
          unless (← Lean.Meta.whnfR (← Lean.Meta.inferType projection)).isSort do return none
          return some (index, fieldIndex, ← Lean.Meta.whnf projection)
    return some (callee, leading, carriers)


end
