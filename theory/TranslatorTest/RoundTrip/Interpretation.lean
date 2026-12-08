module

public meta import Lean.ToExpr
public meta import Semantics.Term
public meta import Translator.Translate
meta import Lean.Elab.Deriving.ToExpr
public meta import Translator.Lean.Body

/-!
# Interpretation

The module defines the interpretation under which the round trip closes the body of a function
against its definition: the types of the package and their semantic types, the structures and the
bundled structures that the definition uses, and the value of a function at the semantic types of
its explicit parameters.

## Implementation Notes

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
-/

open Translator Translator.Lean

public meta section

deriving instance Lean.ToExpr for Core.Reference
deriving instance Lean.ToExpr for Core.Primitive
deriving instance Lean.ToExpr for Core.Former
deriving instance Lean.ToExpr for Core.TypeTerm, Core.Constructor, Core.Argument, Core.NamedType
deriving instance Lean.ToExpr for Core.Pattern
deriving instance Lean.ToExpr for Core.Binder
deriving instance Lean.ToExpr for Core.Term
deriving instance Lean.ToExpr for Core.Body
deriving instance Lean.ToExpr for Core.SemanticType, Core.SemanticTypes

-- The instances take the names that Lean gives an instance of a type of another library.
attribute [nolint defsWithUnderscore] instToExprReference_translatorTest
  instToExprReference_translatorTest.toExpr instToExprPrimitive_translatorTest
  instToExprPrimitive_translatorTest.toExpr instToExprFormer_translatorTest
  instToExprFormer_translatorTest.toExpr instToExprTypeTerm_translatorTest
  instToExprConstructor_translatorTest instToExprArgument_translatorTest
  instToExprNamedType_translatorTest instToExprPattern_translatorTest
  instToExprPattern_translatorTest.toExpr instToExprBinder_translatorTest
  instToExprBinder_translatorTest.toExpr instToExprTerm_translatorTest
  instToExprBody_translatorTest instToExprBody_translatorTest.toExpr
  instToExprSemanticType_translatorTest instToExprSemanticTypes_translatorTest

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
declarations of a package that a definition uses: every type parameter of a list by the type of Lean
that the list gives it, and every other as the empty type, the monad with the instance that Lean
synthesizes, a structure whose every type is closed by its type, its fields with their semantic
types, its constructor, and its projections, the bundled structures of a list by the names of their
fields, every declaration among the entries that a computation gives at the types of the
interpretation with its semantic type and its value, whose type the kernel checks against the
semantic type, and every other definition whose type its value closes with its semantic type. -/
def interpretationOf (package : Lean.Name) (value : Lean.Expr)
    (parameters : List (String × Lean.Expr) := []) (monad : Lean.Expr := Lean.mkConst ``Id [0])
    (bundles : List (Core.Reference × List String) := [])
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
  let partialInterpretation := Lean.mkAppN (Lean.mkConst ``Core.Interpretation.mk) #[
    types, monadInstance,
    ← Lean.Meta.mkListLit
      (Lean.mkApp2 (Lean.mkConst ``Sigma [.zero, .zero]) reference structureFamily)
      structureEntries,
    ← Lean.Meta.mkListLit (Lean.toTypeExpr (Core.Reference × List String))
      (bundles.map Lean.toExpr),
    ← Lean.Meta.mkListLit (Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) reference valueType)
      (entriesOf ++ globals)]
  let .forallE _ exceptions _ _ ← Lean.Meta.whnf (← Lean.Meta.inferType partialInterpretation)
    | Lean.throwError "the interpretation takes no exception instances"
  return Lean.mkApp partialInterpretation (← Lean.Meta.mkListLit exceptions.getAppArgs.back! [])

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
    | .const ``Int _, #[] => return some .integer
    | .const ``UInt8 _, #[] => return some .uint8
    | .const ``UInt32 _, #[] => return some .uint32
    | .const ``Float _, #[] => return some .float
    | .const ``ByteArray _, #[] => return some .byteArray
    | .const ``FloatArray _, #[] => return some .floatArray
    | .const ``Prod _, #[first, second] => do
      let some first ← semanticOfExpression parameters fuel first | return none
      let some second ← semanticOfExpression parameters fuel second | return none
      return some (.product none first second)
    | _, _ => return none

/-- Gives the declaration of the core that a function of a package takes at a monad, at the
identity monad where the function is applied at {name}`Id`, and at its monad otherwise, with the
reading of its signature, the declaration without monad where it takes none. -/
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

end
