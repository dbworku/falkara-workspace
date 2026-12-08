/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Lean.Term.Shape

import Translator.Fresh
import Translator.Lean.Evaluate.Literal
import Translator.Lean.Reify
import Translator.Lean.Term.Pattern

/-!
# Application

The module defines the reading of an application of a constant of Lean into a term of the core, by
the rule of the translator that takes the constant or by what the environment tells of it.
-/

public section

namespace Translator.Lean

open Falkara

/-- Tells whether an expression is a carrier projection of a local variable. -/
def isLocalCarrierProjection (expression : Lean.Expr) : Lean.MetaM Bool := do
  match expression.consumeMData with
  | .proj _ _ (.fvar _) => return true
  | e =>
    let .const name _ := e.getAppFn | return false
    let environment ← Lean.getEnv
    let some info := environment.getProjectionFnInfo? name | return false
    unless (ExportTypeScript.exportsOf environment).any fun declared ↦
        ExportTypeScript.labels environment declared.declaration name.getPrefix do
      return false
    return (e.getAppArgs.toList.drop info.numParams).map Lean.Expr.consumeMData matches [.fvar _]


/-- Reads an application of a constant into a term of the core by the rule that takes the constant
or else by what the environment tells of it, given the types that the application expects of its
arguments, the positional arity of each parameter, which arguments are explicit, and the reading of
an argument at its expected type and positional arity, or refuses inside the active local context
where neither reads the application. -/
def applicationOf (context : TermContext) (fuel : Nat) (expected : Option Lean.Expr) (cap : Nat)
    (expression : Lean.Expr) (rule : Option Translation.Rule) (head : Head)
    (domains : List (Option Lean.Expr)) (parameters : List (Bool × Nat)) (explicit : List Bool)
    (translate : Option Lean.Expr → Lean.Expr → Nat → Lean.MetaM Core.Term) :
    Lean.MetaM Core.Term := do
  let rules := context.rules
  let arguments := expression.getAppArgs.toList
  let domain := domainOf arguments
  let action : Option Translation.Action := rule.map (·.action)
  let function? : Option (Nat × List Nat × Bool) := match action with
    | some (.primitive .optionMap) => some (2, [3], false)
    | some (.primitive .monadMap) | some (.primitive .sumMap)
    | some (.primitive .monadicStreamMap) => some (4, [5], false)
    | some (.primitive .monadBind) => some (5, [4], true)
    | some (.primitive .monadMap₂) => some (5, [6, 7], false)
    | _ => none
  let elementOf := fun (whole : Bool) ↦ expected.bindM fun type ↦ do
    return match ← normalizedOf rules type with
      | shape@(.app _ element) => some (if whole then shape else element)
      | _ => none
  let (arguments, domains) ← match function?, action with
    | some (index, values, whole), _ => do
      let some function := arguments[index]? | pure (arguments, domains)
      let (function, type) ← mappedFunctionOf rules fuel (← elementOf whole)
        (values.filterMap (arguments[·]?)) function
      pure (arguments.set index function, type.elim domains (domains.set index ∘ some))
    | none, some (.primitive .booleanCond) => do
      let branches := arguments.length - 2
      let pairs ← (arguments.zip domains).zipIdx.mapM fun ((argument, domain), index) ↦ do
        if index ≥ branches then
          if let some (.forallE _ proposition codomain _) := domain then
            if ← Lean.Meta.isProp proposition then
              let .lam _ _ body _ := argument.consumeMData | refuse (.proofBranch expression)
              if body.hasLooseBVar 0 then refuse (.proofBranch expression)
              return (body.lowerLooseBVars 1 1, expected.orElse fun _ ↦
                if codomain.hasLooseBVar 0 then none else some (codomain.lowerLooseBVars 1 1))
          return (argument, expected.orElse fun _ ↦ domain)
        return (argument, domain)
      pure pairs.unzip
    | none, some (.primitive .monadPure) =>
      pure (arguments, (← elementOf false).elim domains (domains.set 3 ∘ some))
    | _, _ => pure (arguments, domains)
  let kept? := match action with
    | some (.erase kept) => some kept
    | some (.structural .morphism) => some (arguments.length - 1)
    | _ => none
  let domains ← match kept?, expected with
    | some kept, some type => do
      let codomain := (morphismOf? rules (← normalizedOf rules type)).map Prod.snd
      pure (match domains[kept]?, codomain with
        | some (some (.forallE binder argument _ binderInfo)), some codomain =>
          domains.set kept (some (.forallE binder argument codomain binderInfo))
        | _, _ => domains)
    | _, _ => pure domains
  let argumentAt := fun (index : Nat) ↦
    arguments[index]?.getDM (refuse (.noTestExpression expression))
  let translateAt := fun (index : Nat) ↦ do
    translate (domains[index]?).join (← argumentAt index)
      (if action == some (.primitive .booleanCond) && index + 2 ≥ arguments.length then cap
        else (parameters[index]?.map (·.2)).getD 0)
  let explicitIndices := (List.range arguments.length).filter (explicit.getD · false)
  let explicitArguments := explicitIndices.filterMap (arguments[·]?)
  let natural : Lean.MetaM Nat := match explicitArguments.map Lean.Expr.consumeMData with
    | [.lit (.natVal value)] => pure value
    | _ => refuse (.noTestExpression expression)
  let some action := action | match head with
    | .projection field parameters => return .field (← translateAt parameters) field
    | .constructor reference names parameters => do
      let indices := (List.range names.length).map (· + parameters)
      return .construct reference none (names.zip (← indices.mapM translateAt))
    | .bundle reference names parameters => do
      let indexed := names.zipIdx.map fun ((name, isType), offset) ↦
        (name, isType, parameters + offset)
      let carrier ← match indexed.filter (·.2.1) with
        | [(_, _, carrier)] =>
          let some carrier := arguments[carrier]? | refuse (.unreadCarrier expression)
          if ← isLocalCarrierProjection carrier then pure none
          else match ← context.typeOf carrier with
            | some type => pure (some type)
            | none => refuse (.unreadCarrier expression)
        | _ => refuse (.unreadCarrier expression)
      let fields ← (indexed.filter (!·.2.1)).mapM fun (name, _, index) ↦
        return (name, ← translateAt index)
      return .construct reference carrier fields
    | .function reference true => return .call (.global reference []) []
    | .function reference false => return .global reference (← explicitIndices.mapM translateAt)
    | .plain => refuse (.noTestExpression expression)
  match action, explicitIndices with
  | .structural .pair, [first, second] => do
    let fields ← match ← expected.bindM fun type ↦ do
        recordFieldsOf? rules (← normalizedOf rules type) with
      | none => recordFieldsOf? rules (← shapeOf rules fuel expression)
      | fields => pure fields
    return .pair (pairFieldsOf fields) (← translateAt first) (← translateAt second)
  | .structural .first, [pair] | .structural .second, [pair] => do
    let fields ← recordFieldsOf? rules (← shapeOf rules fuel (← argumentAt pair))
    return pairComponentOf fields (← translateAt pair) (action == .structural .first)
  | .structural .coercion, [function, argument] => do
    let function := (← argumentAt function).consumeMData
    let .const erased _ := function.getAppFn | refuse (.noTestExpression expression)
    let erasedArguments := function.getAppArgs.toList
    let some { action := .erase kept, .. } := Translation.ruleOf? rules erased
        erasedArguments.length (domainOf erasedArguments)
      | refuse (.noTestExpression expression)
    let some morphism := erasedArguments[kept]? | refuse (.noTestExpression expression)
    let erasedDomains ← domainsOf erasedArguments (← Lean.Meta.inferType function.getAppFn)
    return .applyMorphism (← translate (erasedDomains[kept]?).join morphism 0)
      (← translateAt argument)
  | .structural .head, [stream] => do
    let some (.fvar stream) := arguments[stream]?.map Lean.Expr.consumeMData
      | refuse (.undrawnHead expression)
    let stream := (← stream.getUserName).toString
    unless context.streams.contains stream do refuse (.undrawnHead expression)
    return .element (.sample stream) 0
  | .erase kept, _ => translateAt kept
  | .structural .morphism, [function] => return .morphism (← translateAt function)
  | .structural .rationalFraction, _ => do
    if expression.hasFVar || expression.hasMVar then refuse (.noTestExpression expression)
    match Evaluate.rationalOf (← Lean.getEnv) fuel expression with
    | .ok (.rational numerator denominator) => return .ofRat (mkRat numerator denominator)
    | .error reason => refuse reason
    | _ => refuse (.noTestExpression expression)
  | .structural .characterLiteral, _ => return .character (Char.ofNat (← natural))
  | .structural .naturalLiteral, _ => return .number (← natural)
  | .structural .numeral, _ =>
    let .constant constant := domain | refuse (.noTestExpression expression)
    let some former := Translation.formerOf? rules constant | refuse (.noTestExpression expression)
    match explicitArguments.map Lean.Expr.consumeMData with
    | [.lit (.natVal value)] => return .numeral former value 0
    | [.lit (.natVal mantissa), .const sign _, .lit (.natVal exponent)] =>
      let negative := (Translation.constantsOf rules (.primitive .booleanTrue)).contains sign
      return .numeral former mantissa (if negative then -exponent else exponent)
    | _ => refuse (.noTestExpression expression)
  | .structural .arrayNil, [] => return .array []
  | .structural .unitValue, [] => return .unit
  | .structural .arrayCons, [head, tail] => do
    let head ← translateAt head
    let .array elements ← translateAt tail | refuse (.noTestExpression expression)
    return .array (head :: elements)
  | .structural .functorMap, [functor, morphism] => do
    let some (.fvar functor) := arguments[functor]?.map Lean.Expr.consumeMData
      | refuse (.noTestExpression expression)
    return .functorMap (← functor.getUserName).toString (← translateAt morphism)
  | .primitive primitive, explicitIndices => do
    if let some reason := context.unavailable primitive then
      refuse (.unavailablePrimitive expression reason)
    match primitive, explicitIndices with
    | .rationalLiteral, _ => return .primitive primitive [.natural (← natural)]
    | .streamZip, [function, first, second] => do
      let function ← argumentAt function
      let paired := function.consumeMData
      unless paired.getAppNumArgs == 2 &&
          paired.getAppFn.constName?.any (Translation.isStructural rules .pair) do
        refuse (.zipWithoutPairs expression function)
      return .primitive primitive [← translateAt first, ← translateAt second]
    | .streamUnfold, [step, seed] | .sequenceUnfold, [step, seed] => do
      let stepFunction ← argumentAt step
      let step ← translateAt step
      let seed ← translateAt seed
      let fields ← match ← Lean.Meta.whnf (← shapeOf rules fuel stepFunction) with
        | .forallE _ _ codomain _ =>
          if codomain.hasLooseBVars then pure none else
          match primitive, ← normalizedOf rules codomain.headBeta with
          | .sequenceUnfold, .app _ element => recordFieldsOf? rules element
          | .sequenceUnfold, _ => pure none
          | _, codomain => recordFieldsOf? rules codomain
        | _ => pure none
      let some (first, second) := pairFieldsOf fields | return .primitive primitive [step, seed]
      let used := step.names true ++ seed.names true
      let current := Core.readableName used ["state", "current", "seed"]
      let result := Core.readableName (current :: used) ["step", "result", "pair"]
      let pair := Core.Term.pair none (.field (.bound result) first) (.field (.bound result) second)
      let paired := match primitive with
        | .sequenceUnfold => Core.Term.lambda [⟨.name current, none⟩]
            (.primitive .optionMap
              [.lambda [⟨.name result, none⟩] pair, .call step [.bound current]])
        | _ => .lambda [⟨.name current, none⟩] (.bind result (.call step [.bound current]) pair)
      return .primitive primitive [paired, seed]
    | .streamMapAccum, _ => do
      if let some step := arguments[3]? then
        if let .forallE _ _ (.forallE _ _ codomain _) _ ←
            Lean.Meta.whnf (← shapeOf rules fuel step) then
          unless codomain.hasLooseBVars do
            if (← recordFieldsOf? rules (← normalizedOf rules codomain.headBeta)).isSome then
              refuse (.recordStep expression)
      return .primitive primitive (← explicitIndices.mapM translateAt)
    | .streamMap, [function, stream] | .sequenceMap, [function, stream] => do
      let mapped := (← argumentAt function).consumeMData
      let fields ← match ← shapeOf rules fuel (← argumentAt stream) with
        | .app _ element => recordFieldsOf? rules element
        | _ => pure none
      let first? := match mapped.getAppFn, mapped.getAppNumArgs with
        | .const projection _, 2 => [true, false].find? fun first ↦
          Translation.isStructural rules (if first then .first else .second) projection
        | _, _ => none
      let mapped ← match first? with
        | some first => pure (.lambda [⟨.name "value", none⟩]
            (pairComponentOf fields (.bound "value") first))
        | none => translateAt function
      return .primitive primitive [mapped, ← translateAt stream]
    | .arrayGet, _ => do
      -- An element of an array by its index takes the default of its type, which Lean gives beyond
      -- the end of the array, as an explicit argument after the others in place of the instance
      -- that gives it.
      let [_, _, element, _, _, inhabited, _, _] := arguments
        | return .primitive primitive (← explicitIndices.mapM translateAt)
      let element ← Lean.instantiateMVars element
      let default ← Lean.Meta.mkAppOptM ``Inhabited.default #[element, inhabited]
      let name := expression.getAppFn.constName
      let value ← match Evaluate.literalOf (← Lean.getEnv) context.packageNamespace name fuel
          element default with
        | .ok value => pure value
        | .error reason => refuse reason
      let some default ← (expressionOf? element value).run | refuse (.noValue name element)
      let elements ← (explicitIndices.filter (· != 5)).mapM translateAt
      return .primitive primitive (elements ++ [← translate (some element) default 0])
    | primitive, explicitIndices =>
      return .primitive primitive (← explicitIndices.mapM translateAt)
  | _, _ => refuse (.noTestExpression expression)

end Translator.Lean
