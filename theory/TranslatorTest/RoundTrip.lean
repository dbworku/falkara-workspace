module

meta import Binding.Effect.Export
meta import Binding.Effect.Rules
meta import Lean.Elab.Deriving.ToExpr
meta import Lean.Elab.Tactic
meta import Lean.Elab.Term
meta import Lean.Parser.Term
public meta import Lean.ToExpr
public meta import Semantics.Term
meta import Translator.Lean.Body
meta import Translator.Translate
meta import Translator.Target.Lean.Print
import Binding.Effect.Cli.Filename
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
import Translation.Instances
import Translation.Rules
import all Binding.Effect.Model
import all Falkara.Cli.Filename
import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
import all Falkara.References
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Functor
import all Falkara.Simulation.Coalgebra.DeterministicAutomaton
import all Falkara.Simulation.Coalgebra.MealyMachine
import all Falkara.Simulation.Coalgebra.ResumptionCoalgebra
import all Falkara.Simulation.Coalgebra.SequenceCoalgebra
import all Falkara.Simulation.Coalgebra.StreamCoalgebra
import all Falkara.Simulation.Functor.BinaryCoproductFunctor
import all Falkara.Simulation.Functor.BinaryProductFunctor
import all Falkara.Simulation.Functor.ExponentFunctor

/-!
# Round Trip

The module defines the round trip of the translator over every declaration of Falkara Simulation
that the binding exports to TypeScript: the core of a declaration printed back into Lean
and closed against the declaration it was read from by `rfl`, where the core has a term of Lean.
The object of every functor, type constructor, and curried functor at a type closes by `rfl`, that
of the functor of the exponents, a morphism of the category of types, among them, and a bundled
structure, a class of functors, and a function have no term of Lean that the core gives, each for
its reason.

The body of every function of Falkara Simulation, Falkara Presentation, and Falkara Cli that the
reading reads closes against the definition it was read from by its denotation where the
denotation covers it: the kernel of Lean checks the theorem that the body means the definition at
the semantic type of the signature of the function, for every type of Lean of every type parameter
and of the carrier of every bundled structure that it takes, and for every lawful monad where the
monad is a type parameter, under the interpretation of the declarations of its package that the
definition uses, by `rfl` or else by the congruence of the unfold that both apply, at steps that
differ by an option mapped by the pair of the components of every pair, the identity by the eta rule
of pairs, which `Option.map_id'` closes. Every function of the three packages closes by its
denotation, the checked quotients and the binary map of two options of the chromaticity and the
conditions of a filename among them, where Lean decides again every proposition that stands for a
boolean, and every function of Falkara Simulation by `rfl` but the behavior of a sequence coalgebra,
which closes by the congruence, as its step gives a record within an option, which the translation
maps to a pair. A function in a monad that applies an operation of the monad closes at its monad as
a type parameter, and at the identity monad as well, as the body whose operations the identity
erases, against the definition at the identity monad, so the erasure that writes the function at
the identity monad adds no trust. A function that calls another function of the theory at its type
parameters, such as the identity machine, which calls the machine of a function, closes under the
interpretation that gives the callee at the instance of the call.

The action of every instance that the reading reads from the equation of its functor closes against
the right side of the equation by its denotation, as a function of the morphism and the value, but
the action of the composite of two functors, whose object applies two functors that are type
parameters, which no semantic type reads. The printer prints that action back into Lean as a
function of the morphism and the value, and it closes against the right side of the equation by
`rfl`, and the equation itself closes against the functor of Mathlib by `rfl`. The printer closes
every body that the denotation does not cover in the same way, with the reason why the denotation
does not cover it, which no body of the three packages is.

## Implementation Notes

The check closes a printed object against the object that the reading takes it from, the object of
the functor at a local type, by the definitional equality that `rfl` decides, which unfolds the
declarations of the theory and of Mathlib.

The interpretation under which a body means its definition gives every type parameter and every
carrier the variable of the theorem of its name, the monad the monad of the definition, every
structure of the package that the definition uses its type, its fields with the semantic types that
the reading gives them, its constructor, and its projections, every bundled structure of the
package, every function of the package that the definition calls at type parameters its value at
the instance of the call, and every other definition of the package that it uses its value with its
semantic type, so a declaration of the theory means the declaration itself. The definition is the
definition at the lowest universe, as the semantic types lie there, and nothing is checked of it at
a higher universe. A bundled parameter means the record of its value fields and the definition
takes the structure of the carrier and of the record, and a bundled result gives the record of its
value fields, so the kernel checks that the carrier of the result is the type that the signature
names. The kernel checks the theorem as a declaration that the check never adds to the environment,
so a wrong denotation fails as a type error of the kernel, and the kernel tells a body that the
denotation covers from one it does not as well, as it reduces the denotation to an option.

A bundled structure and a class of functors are declarations of fields rather than terms, so
neither has a term to close.

The checks compare the results with their expected values by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Lean

meta section

deriving instance Lean.ToExpr for Core.Reference
deriving instance Lean.ToExpr for Core.Primitive
deriving instance Lean.ToExpr for Core.TypeTerm, Core.Constructor, Core.Argument, Core.NamedType
deriving instance Lean.ToExpr for Core.Pattern
deriving instance Lean.ToExpr for Core.Binder
deriving instance Lean.ToExpr for Core.Term
deriving instance Lean.ToExpr for Core.Body
deriving instance Lean.ToExpr for Core.SemanticType

-- The instances take the names that Lean gives an instance of a type of another library.
attribute [nolint defsWithUnderscore] instToExprReference_translatorTest
  instToExprReference_translatorTest.toExpr instToExprPrimitive_translatorTest
  instToExprPrimitive_translatorTest.toExpr instToExprTypeTerm_translatorTest
  instToExprConstructor_translatorTest instToExprArgument_translatorTest
  instToExprNamedType_translatorTest instToExprPattern_translatorTest
  instToExprPattern_translatorTest.toExpr instToExprBinder_translatorTest
  instToExprBinder_translatorTest.toExpr instToExprTerm_translatorTest
  instToExprBody_translatorTest instToExprBody_translatorTest.toExpr
  instToExprSemanticType_translatorTest instToExprSemanticType_translatorTest.toExpr

/-- Gives the bundled structures of a package, each by its reference, its type parameters, and its
fields, as the core declares them. -/
def bundlesOf (package : Lean.Name) : Lean.MetaM (List (Core.Reference ×
    List (Core.TypeParameter Core.Argument) × List (Core.Field Core.TypeTerm))) := do
  let environment ← Lean.getEnv
  let names := (environment.header.moduleNames.toList.filter package.isPrefixOf).flatMap
    fun module ↦ (Source.moduleOf environment module).declarations
  names.flatMapM fun name ↦ do
    unless (← kindOf name) matches .bundled do return []
    return (← declarationsOf package name).filterMap fun
      | .bundle reference _ _ _ typeParameters _ fields => some (reference, typeParameters, fields)
      | _ => none

/-- Gives the interpretation, as an expression of Lean, of the type parameters, the monad, and the
declarations of a package that a definition uses: every type parameter of a list by the type of
Lean that the list gives it, and every other as the empty type, the monad with the instance that
Lean synthesizes, a structure whose every type is closed by its type, its fields with their
semantic types, its constructor, and its projections, the bundled structures of a list, every
declaration among the entries that a computation gives at the types of the interpretation with its
semantic type and its value, whose type the kernel checks against the semantic type, and every
other definition whose type is closed by its value with its semantic type. -/
def interpretationOf (package : Lean.Name) (value : Lean.Expr)
    (parameters : List (String × Lean.Expr) := []) (monad : Lean.Expr := Lean.mkConst ``Id [0])
    (bundles : List Core.Reference := [])
    (entries : Lean.Expr → Lean.MetaM (List (Core.Reference × Core.SemanticType × Lean.Expr)) :=
      fun _ ↦ pure []) :
    Lean.MetaM Lean.Expr := do
  let environment ← Lean.getEnv
  let context ← contextOf package
  let used := value.getUsedConstants.toList.filter package.isPrefixOf
  let reference := Lean.mkConst ``Core.Reference
  let semanticType := Lean.mkConst ``Core.SemanticType
  -- The semantic type that a closed type of Lean takes, as the reading gives its type of the core.
  let semanticOf := fun (type : Lean.Expr) ↦ do
    return (← coreTypeOf context package type).bind (·.semantic? {})
  let structures ← used.filterMapM fun name ↦ do
    unless Lean.isStructure environment name do return none
    let fields ← (Lean.getStructureFields environment name).toList.mapM fun field ↦ do
      let projection ← Lean.Meta.inferType (Lean.mkConst (name ++ field))
      let type ← Lean.Meta.forallTelescope projection fun _ result ↦ pure result
      return (← semanticOf type).map (field.toString, ·)
    let some fields := fields.mapM id | return none
    return some (name, ← declarationReferenceOf package name, fields)
  -- A structure stands for its type, decided by the equality of references that the kernel
  -- reduces, and every other reference for the empty type.
  let named ← Lean.Meta.withLocalDeclD `reference reference fun bound ↦ do
    let type ← structures.foldrM (init := Lean.mkConst ``PEmpty [.one])
      fun (name, core, _) rest ↦ do
        return Lean.mkApp5 (Lean.mkConst ``ite [.succ .one]) (Lean.mkSort .one)
          (← Lean.Meta.mkEq bound (Lean.toExpr core))
          (Lean.mkApp2 (Lean.mkConst ``Core.Reference.decEq) bound (Lean.toExpr core))
          (Lean.mkConst name) rest
    Lean.Meta.mkLambdaFVars #[bound] type
  -- A type parameter stands for its type, decided by the equality of strings that the kernel
  -- reduces, and every other name for the empty type.
  let parametersFunction ← Lean.Meta.withLocalDeclD `name (Lean.mkConst ``String) fun bound ↦ do
    let type ← parameters.foldrM (init := Lean.mkConst ``PEmpty [.one])
      fun (name, parameter) rest ↦ do
        return Lean.mkApp5 (Lean.mkConst ``ite [.succ .one]) (Lean.mkSort .one)
          (← Lean.Meta.mkEq bound (Lean.toExpr name))
          (Lean.mkApp2 (Lean.mkConst ``instDecidableEqString) bound (Lean.toExpr name)) parameter
          rest
    Lean.Meta.mkLambdaFVars #[bound] type
  let types := Lean.mkApp3 (Lean.mkConst ``Core.Types.mk) named parametersFunction monad
  let monadInstance ← Lean.Meta.synthInstance (Lean.mkApp (Lean.mkConst ``Monad [0, 0]) monad)
  let structureFamily ← Lean.Meta.withLocalDeclD `reference reference fun bound ↦
    Lean.Meta.mkLambdaFVars #[bound]
      (Lean.mkApp2 (Lean.mkConst ``Core.StructureInterpretation) types bound)
  let structureEntries ← structures.mapM fun (name, core, fields) ↦ do
    let fieldTypes := Lean.toExpr fields
    let values := Lean.mkApp2 (Lean.mkConst ``Core.Context.Denotation) types fieldTypes
    -- The structure of the values of the fields, each the first component of the rest before it.
    let make ← Lean.Meta.withLocalDeclD `values values fun bound ↦ do
      let (arguments, _) ← fields.foldlM (init := (#[], bound)) fun (arguments, rest) _ ↦ do
        return (arguments.push (← Lean.Meta.mkAppM ``Prod.fst #[rest]),
          ← Lean.Meta.mkAppM ``Prod.snd #[rest])
      Lean.Meta.mkLambdaFVars #[bound]
        (Lean.mkAppN (Lean.mkConst (Lean.getStructureCtor environment name).name) arguments)
    let project ← Lean.Meta.withLocalDeclD `whole (Lean.mkConst name) fun bound ↦ do
      let tuple ← fields.foldrM (init := Lean.mkConst ``Unit.unit) fun (field, _) rest ↦
        Lean.Meta.mkAppM ``Prod.mk #[Lean.mkApp (Lean.mkConst (name.str field)) bound, rest]
      Lean.Meta.mkLambdaFVars #[bound] tuple
    return Lean.mkApp4 (Lean.mkConst ``Sigma.mk [.zero, .zero]) reference structureFamily
      (Lean.toExpr core) (Lean.mkAppN (Lean.mkConst ``Core.StructureInterpretation.mk)
        #[types, Lean.toExpr core, fieldTypes, make, project])
  let valueFamily ← Lean.Meta.withLocalDeclD `type semanticType fun bound ↦
    Lean.Meta.mkLambdaFVars #[bound]
      (Lean.mkApp2 (Lean.mkConst ``Core.SemanticType.Denotation) types bound)
  let valueType := Lean.mkApp2 (Lean.mkConst ``Sigma [.zero, .zero]) semanticType valueFamily
  let globals ← used.filterMapM fun name ↦ do
    let some (.defnInfo information) := environment.find? name | return none
    if ← Lean.isProjectionFn name then return none
    let some type ← semanticOf information.type | return none
    return some (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) reference valueType
      (Lean.toExpr (← declarationReferenceOf package name))
      (Lean.mkApp4 (Lean.mkConst ``Sigma.mk [.zero, .zero]) semanticType valueFamily
        (Lean.toExpr type) (Lean.mkConst name)))
  let entriesOf := (← entries types).map fun (callee, type, entryValue) ↦
    Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) reference valueType (Lean.toExpr callee)
      (Lean.mkApp4 (Lean.mkConst ``Sigma.mk [.zero, .zero]) semanticType valueFamily
        (Lean.toExpr type) entryValue)
  return Lean.mkAppN (Lean.mkConst ``Core.Interpretation.mk) #[types, monadInstance,
    ← Lean.Meta.mkListLit
      (Lean.mkApp2 (Lean.mkConst ``Sigma [.zero, .zero]) reference structureFamily)
      structureEntries,
    ← Lean.Meta.mkListLit reference (bundles.map Lean.toExpr),
    ← Lean.Meta.mkListLit (Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) reference valueType)
      (entriesOf ++ globals)]

/-- Gives the value of Lean that a function means at the semantic types of its explicit parameters,
given the function applied to every argument before them: the function of the values of those
types, which applies the function to every value, the structure of its carrier and of its record
where the parameter is a bundled structure, and gives the record of the result where the result is
one. The carrier of the field of a bundled parameter is the expression that a function gives at the
index of the parameter and of the field. -/
def recordFunctionOf (types function : Lean.Expr) (domains : List Core.SemanticType)
    (carrierOf : Nat → Nat → Option Lean.Expr) : Lean.MetaM Lean.Expr := do
  let environment ← Lean.getEnv
  let denotationOf := fun (type : Core.SemanticType) ↦
    Lean.mkApp2 (Lean.mkConst ``Core.SemanticType.Denotation) types (Lean.toExpr type)
  let declarations := domains.zipIdx.map fun (domain, index) ↦
    (Lean.Name.mkSimple s!"x{index}", fun _ ↦ pure (denotationOf domain))
  Lean.Meta.withLocalDeclsD declarations.toArray fun values ↦ do
    let applied ← values.zipIdx.foldlM (init := function) fun applied (x, index) ↦ do
      let .forallE _ domain _ _ ← Lean.Meta.whnf (← Lean.Meta.inferType applied)
        | Lean.throwError "the function takes fewer parameters"
      let domain ← Lean.Meta.whnfR domain
      let some structureName ← bundledOf domain | return Lean.mkApp applied x
      -- The structure of the carrier and of the record, every value field a component of it.
      let fields := Lean.getStructureFields environment structureName
      let (arguments, _) ← fields.zipIdx.foldlM (init := (#[], x))
        fun (arguments, rest) (_, field) ↦ do
        match carrierOf index field with
        | some carrier => return (arguments.push carrier, rest)
        | none =>
          return (arguments.push (Lean.mkProj ``Prod 0 rest), Lean.mkProj ``Prod 1 rest)
      let constructor := Lean.getStructureCtor environment structureName
      return Lean.mkApp applied (Lean.mkAppN
        (Lean.mkConst constructor.name domain.getAppFn.constLevels!)
        (domain.getAppArgs ++ arguments))
    let resultType ← Lean.Meta.whnfR (← Lean.Meta.inferType applied)
    let result ← match ← bundledOf resultType with
      | none => pure applied
      | some structureName => do
        -- The record of the value fields of the result.
        let fields ← (Lean.getStructureFields environment structureName).toList.filterMapM
          fun field ↦ do
            let projection ← Lean.Meta.mkProjection applied field
            if (← Lean.Meta.whnfR (← Lean.Meta.inferType projection)).isSort then return none
            return some projection
        fields.foldrM (init := Lean.mkConst ``Unit.unit) fun field rest ↦
          Lean.Meta.mkAppM ``Prod.mk #[field, rest]
    Lean.Meta.mkLambdaFVars values result

/-- Gives the semantic type that a type of Lean stands for in the statement of a denotation, or
none: a type parameter or a carrier of the statement by its name, the type of one value, a type of
data, and a product without names. -/
def semanticOfExpression (parameters : List (String × Lean.Expr)) :
    Nat → Lean.Expr → Lean.MetaM (Option Core.SemanticType)
  | 0, _ => pure none
  | fuel + 1, type => do
    let type ← Lean.Meta.whnfR type
    if let some (name, _) := parameters.find? (·.2 == type) then return some (.parameter name)
    match type.getAppFn, type.getAppArgs with
    | .const ``PUnit _, #[] => return some .unit
    | .const ``Rat _, #[] => return some .rational
    | .const ``Bool _, #[] => return some .boolean
    | .const ``String _, #[] => return some .string
    | .const ``Char _, #[] => return some .character
    | .const ``Nat _, #[] => return some .natural
    | .const ``Prod _, #[first, second] => do
      let some first ← semanticOfExpression parameters fuel first | return none
      let some second ← semanticOfExpression parameters fuel second | return none
      return some (.product none first second)
    | _, _ => return none

/-- Gives the declaration of the core that a function of a package takes at a monad, at the
identity monad where the function is applied at `Id`, and at its monad otherwise, with the reading
of its signature, the declaration without monad where it takes none. -/
def functionAtMonadOf (package name : Lean.Name) (atIdentity : Bool) :
    Lean.MetaM (Option (Core.TypeReading × Core.TypeTerm)) := do
  let context ← contextOf package
  let functions := (← declarationsOf package name).filterMap fun
    | .function _ _ _ _ monad signature _ => some (monad, signature)
    | _ => none
  let some (monad, signature) := functions.find? fun (monad, _) ↦
      (monad == some .identity) == atIdentity
    | return none
  return some (match monad with
    | some (.parameter parameter) => { monads := [parameter] }
    | some (.computation ..) => { computation := context.effect }
    | _ => {}, signature)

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
  let domains := (List.range explicit.size).foldl (init := ([], type))
    fun (domains, rest) _ ↦ match rest with
      | .function domain codomain => (domains ++ [domain], codomain)
      | rest => (domains, rest)
  let value ← recordFunctionOf types (Lean.mkAppN (Lean.mkConst callee levels) leading) domains.1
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

/-- Gives how a body closes by its denotation under an interpretation at a semantic type against a
meaning, for every value of the variables of a list: `rfl` where the kernel of Lean accepts the
theorem that the body means the meaning by definition alone, a congruence where the kernel accepts
the proof that the congruence of the unfold that both apply, unfolded from a declaration, gives,
and the reason otherwise, or the reason why the denotation does not cover the body. -/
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
  let goal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq reduced (some_ meaning))
  let .ok tactic := Lean.Parser.runParserCategory environment `tactic
      s!"(apply congrArg some; funext; simp only [Translator.Core.Primitive.denote]; \
        delta {declaration}; congr 1; funext current; exact Option.map_id')"
    | return .error "the tactic does not parse"
  let remaining ← try Lean.Elab.Tactic.run goal.mvarId! (Lean.Elab.Tactic.evalTactic tactic)
    catch _ => pure [goal.mvarId!]
  unless remaining.isEmpty do return .ok "the denotation differs"
  return .ok (if ← check goal then "a congruence by the denotation" else "the denotation differs")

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
      pure (Except.ok (← interpretationOf package value parameters monadValue (bundles.map (·.1))
        fun types ↦ calls.mapM fun (callee, arguments, callCarriers) ↦
          calleeEntryOf bundles package parameters types callee arguments callCarriers))
    catch failure => pure (.error (← failure.toMessageData.toString))
  let interpretation ← match interpretation with
    | .ok interpretation => pure interpretation
    | .error reason => return .error reason
  let types := Lean.mkApp (Lean.mkConst ``Core.Interpretation.types) interpretation
  let domains := (List.range body.parameters.length).foldl (init := ([], type))
    fun (domains, rest) _ ↦ match rest with
      | .function domain codomain => (domains ++ [domain], codomain)
      | rest => (domains, rest)
  unless domains.1.length == body.parameters.length do
    return .error "the signature takes other parameters than the body"
  let meaning ← recordFunctionOf types (Lean.mkAppN (Lean.mkConst name levels) leading)
    domains.1 carrierOf
  computation (bound ++ carrierTypes) interpretation type meaning

/-- Gives how the body of a function of a package closes against its definition by the denotation
of the body, at the monad of the function or at the identity monad: `rfl` where the kernel of Lean
accepts that the body means the definition at the semantic type of its signature, for every type of
Lean of every type parameter and of the carrier of every bundled structure that it takes, and for
every lawful monad where its monad is a parameter, a congruence where the kernel accepts the proof
that the congruence of the unfold that both apply gives, and the reason otherwise, or the reason
why the denotation does not cover the body. -/
def denotationOf (bundles : List (Core.Reference × List (Core.TypeParameter Core.Argument) ×
      List (Core.Field Core.TypeTerm)))
    (package name : Lean.Name) (body : Core.Body) (atIdentity : Bool) :
    Lean.Elab.TermElabM (Except String String) :=
  withStatement bundles package name body atIdentity (closeByDenotation name · · body)

/-- Gives how the action of the instance of a functor of a package closes against the right side of
the equation of the functor by the denotation of its body, as `denotationOf` closes a function: the
action means the function of the morphism and the value to the right side, at the semantic type of
the function from the morphism of the type that the functor maps to the type that it maps it to, to
the function from the object at the one to the object at the other, for every type of Lean of every
other variable of the equation. -/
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
  let type := Core.SemanticType.function (.morphism (.parameter domain) (.parameter codomain))
    (.function objectAtDomain objectAtCodomain)
  -- The monad of a functor of computations is the functor at its other variables.
  let monad := if object matches .computation .. then
      Lean.mkAppN (Lean.mkConst functor levels) ((parameters.filter fun (name, _) ↦
        name != domain && name != codomain).map (·.2)).toArray
    else Lean.mkConst ``Id [0]
  let interpretation ← interpretationOf package right parameters monad
  closeByDenotation functor bound interpretation body type
    (← Lean.Meta.mkLambdaFVars #[morphism, value] right)

end

/--
info: [("Falkara.Simulation.EffectFunctor", "rfl"),
  ("Falkara.Simulation.Functor", "a class of functors is a declaration of fields"),
  ("Falkara.Simulation.Functor.id", "rfl"), ("Falkara.Simulation.Functor.comp", "rfl"),
  ("Falkara.Simulation.Functor.const", "rfl"), ("Falkara.Simulation.binaryCoproductFunctor", "rfl"),
  ("Falkara.Simulation.binaryProductFunctor", "rfl"), ("Falkara.Simulation.exponentFunctor", "rfl"),
  ("Falkara.Simulation.Coalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.MealyMachine", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.MealyMachine.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.mapInput", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.series", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.parallel", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.ofFunction", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.identity", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.add", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.scale", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.feedback", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.stepsM", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.stepsM", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.stepsM", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.channelM", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM", "a function unbundles its systems")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter fun module ↦
    (`Falkara.Simulation).isPrefixOf module || (`Binding.Effect.Simulation).isPrefixOf module
  let names := modules.flatMap fun module ↦ (Source.moduleOf environment module).declarations
  names.mapM fun name ↦ do
    -- The printed object closes against the object of the reading by `rfl`.
    let close := fun (parameters : List Lean.Expr) (object : Core.TypeTerm)
        (original : Lean.Expr) ↦ do
      let functors ← parameters.filterMapM fun parameter ↦ do
        if isFunctorType rules (← Lean.Meta.inferType parameter) then
          return some (← binderNameOf parameter)
        return none
      match LeanTarget.TypeTerm.toLean { rules, functors, target := "target" } object with
      | .error reason => return reason
      | .ok text =>
        let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term text
          | return s!"the text `{text}` does not parse"
        let printed ← Lean.instantiateMVars (← Lean.Elab.Term.elabTerm parsed none)
        return if ← Lean.Meta.isDefEq printed original then "rfl" else s!"`{text}` differs"
    let declarations ← declarationsOf `Falkara.Simulation name
    let object := declarations.findSome? fun
      | .lambda _ _ _ object | .curried _ _ _ _ object _ => some object
      | _ => none
    let result ← match ← kindOf name, object with
      | .functor, some object =>
        parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
          let some value := value | return "the functor has no value"
          lambdaObjectOf rules value rest fun _ original ↦ close parameters.toList object original
      | .typeConstructor, some object =>
        parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
          let (some value, .forallE _ domain _ _) := (value, rest)
            | return "the type constructor has no value"
          Lean.Meta.withLocalDeclD `target domain fun target ↦
            close parameters.toList object (Lean.mkApp value target)
      | .curriedFunctor, some object =>
        parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
          let (some value, some targetType) := (value, curriedTargetOf? rules rest)
            | return "the curried functor has no value"
          curriedObjectOf rules name value rest fun parameter functor ↦
            lambdaObjectOf rules functor targetType fun _ original ↦
              close (parameters.toList ++ [parameter]) object original
      | .bundled, _ => pure "a bundled structure is a declaration of fields"
      | .functorClass, _ => pure "a class of functors is a declaration of fields"
      | .function, _ => pure "a function unbundles its systems"
      | _, _ => pure "the declaration has no term of the core"
    return (name.toString, result)

-- The list is printed in full, past the depth at which the printer elides a term by default.
set_option pp.deepTerms true in
/--
info: [("Falkara.Simulation.MealyMachine.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.steps", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.mapOutput at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.mapInput", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.series", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.series at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.parallel", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.parallel at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.ofFunction", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.ofFunction at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.identity", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.identity at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.add", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.add at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.scale", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.scale at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.feedback", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.feedback at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.stepsM", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a congruence by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.stepsM", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.stepsM", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.channelM", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.steps", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM", "rfl by the denotation"),
  ("Falkara.Presentation.Tristimulus.add", "rfl by the denotation"),
  ("Falkara.Presentation.Tristimulus.scale", "rfl by the denotation"),
  ("Falkara.Presentation.Chromaticity.z", "rfl by the denotation"),
  ("Falkara.Presentation.Chromaticity.ofTristimulus", "rfl by the denotation"),
  ("Falkara.Cli.isPortableFilenameCharacter", "rfl by the denotation"),
  ("Falkara.Cli.isPortableFilename", "rfl by the denotation"),
  ("Falkara.Cli.hasLeadingHyphenMinus", "rfl by the denotation"),
  ("Falkara.Cli.hasTrailingPeriod", "rfl by the denotation"), ("Falkara.Cli.isReservedName", "rfl by the denotation"),
  ("Falkara.Cli.isFilename", "rfl by the denotation")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  -- Every declaration of the packages, with the namespace of its package.
  let declarations := [`Falkara.Simulation, `Falkara.Presentation, `Falkara.Cli].flatMap
    fun package ↦
    (environment.header.moduleNames.toList.filter package.isPrefixOf).flatMap fun module ↦
      (Source.moduleOf environment module).declarations.map (package, ·)
  let names ← declarations.filterM fun (_, name) ↦ return (← kindOf name) matches .function
  -- A bundled structure takes its carrier, and a structure of data its fields alone.
  let bundles ← declarations.filterMapM fun (package, name) ↦ do
    if (← kindOf name) matches .bundled then
      return some (← declarationReferenceOf package name)
    return none
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  -- The fields of the core take the names that the command `export_typescript` gives them: the
  -- structure of a coalgebra and the output and the next state of the product of a step, and the
  -- fields of the structures of data of Presentation, as Lean names them.
  let fields := [("structure", "str"), ("output", "1"), ("next", "2"), ("X", "X"), ("Y", "Y"),
    ("Z", "Z"), ("x", "x"), ("y", "y")]
  -- The printed term of a body closes against the definition of a declaration, the definition at
  -- the identity monad for the body whose operations of the monad the identity erases.
  let close := fun (information : Lean.ConstantInfo) (term : Core.Term) ↦
    -- The elaboration of a printed body adds the matchers of its patterns to the environment, which
    -- the check leaves as it found it.
    Lean.withoutModifyingEnv do
        parametersOf rules information fun typeParameters rest value? ↦ do
          let some value := value? | return "the function has no value"
          -- The monad of the function names the monad of every operation of the monad.
          let monad ← typeParameters.toList.findSomeM? fun parameter ↦ do
            if isTypeConstructorType (← Lean.Meta.inferType parameter) then
              return some (← binderNameOf parameter)
            return none
          Lean.Meta.lambdaBoundedTelescope value rest.getForallArity fun parameters _ ↦ do
            -- A type parameter of a carrier is the carrier of its parameter, such as `first.V`.
            let carriers ← (← carriersOf parameters.toList).mapM fun (projection, name) ↦ do
              return (name, toString (← Lean.Meta.ppExpr projection))
            let printing : LeanTarget.TermContext :=
              { rules, functors := [], target := "target", parameters := carriers, fields, monad,
                bundles }
            let .ok text := LeanTarget.Term.toLean printing (fuelOf value) term
              | return "the core has no term of Lean"
            let names ← parameters.toList.mapM fun parameter ↦
              (binderNameOf parameter : Lean.MetaM _)
            -- A function without parameters is its body itself.
            let source := if names.isEmpty then text else s!"fun {" ".intercalate names} ↦ {text}"
            let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term source
              | return "the text does not parse"
            let printed ← try
                let printed ← Lean.Elab.Term.withoutErrToSorry
                  (Lean.Elab.Term.elabTermEnsuringType parsed (some rest))
                Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
                pure (some (← Lean.instantiateMVars printed))
              catch _ => pure none
            let some printed := printed | return "the text does not elaborate"
            if ← Lean.Meta.isDefEq printed value then return "rfl"
            -- The two bodies at the parameters, as the unfold that they apply is closed by its
            -- congruence.
            let goal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq (printed.beta parameters)
              (value.beta parameters))
            let .mvar goalId := goal | return "the term differs"
            let .ok tactic := Lean.Parser.runParserCategory (← Lean.getEnv) `tactic
                "(congr 1; funext current; exact Option.map_id')"
              | return "the tactic does not parse"
            let remaining ← try Lean.Elab.Tactic.run goalId (Lean.Elab.Tactic.evalTactic tactic)
              catch _ => pure [goalId]
            return if remaining.isEmpty then "a congruence" else "the term differs"
  let bundled ← [`Falkara.Simulation, `Falkara.Presentation, `Falkara.Cli].mapM fun package ↦
    return (package, ← bundlesOf package)
  -- Every function takes the heartbeats of a command of its own.
  names.flatMapM fun (package, name) ↦ Lean.withCurrHeartbeats do
    match ← bodyOf context package name with
    | .error _ => return [(name.toString, "the body has no term of the core")]
    | .ok body =>
      -- A body that the denotation covers closes by its denotation alone, and every other body by
      -- the printer, with the reason why the denotation does not cover it.
      let closeBy := fun (atIdentity : Bool) (information : Lean.ConstantInfo)
          (term : Core.Term) ↦ do
        -- Every check takes the heartbeats of a command of its own.
        match ← Lean.withCurrHeartbeats <| Lean.withoutModifyingEnv (denotationOf
            ((bundled.lookup package).getD []) package name { body with term } atIdentity) with
        | .ok result => return result
        | .error reason => return s!"{← close information term} by the printer, as {reason}"
      let generic ← closeBy false (← Lean.getConstInfo name) body.term
      -- A function in a monad that applies an operation of the monad closes as well at the
      -- identity monad, by the body whose operations the identity erases.
      match ← functionMonadsOf rules (← Lean.getConstInfo name) with
      | some readings =>
        match readings.find? (·.2 == .identity), Core.Term.atIdentity name 4096 body.term with
        | some (identity, _), .ok erased =>
          return [(name.toString, generic),
            (s!"{name} at the identity monad", ← closeBy true identity erased)]
        | _, _ => return [(name.toString, generic)]
      | none => return [(name.toString, generic)]

/--
info: [("Falkara.Simulation.EffectFunctor", "rfl by the denotation"),
  ("Falkara.Simulation.Functor.id", "rfl by the denotation"),
  ("Falkara.Simulation.Functor.comp", "rfl by the printer, as the object has no semantic type"),
  ("Falkara.Simulation.Functor.const", "rfl by the denotation"),
  ("Falkara.Simulation.binaryCoproductFunctor", "rfl by the denotation"),
  ("Falkara.Simulation.binaryProductFunctor", "rfl by the denotation"),
  ("Falkara.Simulation.exponentFunctor", "rfl by the denotation")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter fun module ↦
    (`Falkara.Simulation).isPrefixOf module || (`Binding.Effect.Simulation).isPrefixOf module
  let names := (modules.flatMap fun module ↦ (Source.moduleOf environment module).declarations)
    |>.filter (Falkara.Translation.instanceEquationOf? environment · |>.isSome)
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  let fields := [("structure", "str"), ("output", "1"), ("next", "2")]
  -- The printed action of an instance closes against the right side of its equation, at the
  -- morphism and the value of the equation.
  names.mapM fun name ↦ Lean.withCurrHeartbeats <| Lean.withoutModifyingEnv do
    let some equation := Falkara.Translation.instanceEquationOf? environment name
      | return (name.toString, "the functor has no equation")
    let .ok body ← instanceBodyOf context `Falkara.Simulation name
      | return (name.toString, "the instance has no body of the core")
    -- An action that the denotation covers closes by its denotation alone, and every other action
    -- by the printer, with the reason why the denotation does not cover it.
    let reason ← match ← instanceDenotationOf `Falkara.Simulation name body with
      | .ok result => return (name.toString, result)
      | .error reason => pure reason
    let result ← Lean.Meta.forallTelescope (← Lean.getConstInfo equation).type
      fun binders statement ↦ do
        let some (_, _, right) := statement.eq? | return "the equation is no equality"
        let original ← Lean.Meta.mkLambdaFVars (binders.extract (binders.size - 2)) right
        let printing : LeanTarget.TermContext :=
          { rules, functors := [], target := "target", fields }
        let .ok text := LeanTarget.Term.toLean printing (fuelOf right) body.term
          | return "the core has no term of Lean"
        let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term
            s!"fun {" ".intercalate body.parameters} ↦ {text}"
          | return "the text does not parse"
        let printed ← try
            let printed ← Lean.Elab.Term.withoutErrToSorry
              (Lean.Elab.Term.elabTermEnsuringType parsed (some (← Lean.Meta.inferType original)))
            Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
            pure (some (← Lean.instantiateMVars printed))
          catch _ => pure none
        let some printed := printed | return "the text does not elaborate"
        return if ← Lean.Meta.isDefEq printed original then "rfl" else "the term differs"
    return (name.toString, s!"{result} by the printer, as {reason}")
