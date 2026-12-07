/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Lean.Meta.WHNF
public import Translator.Fresh -- shake: keep
public import Translator.Lean.Evaluate -- shake: keep
public import Translator.Lean.Reify -- shake: keep
public import Translator.Lean.Term.Application -- shake: keep
public import Translator.Lean.Term.Pattern

/-!
# Term

The module defines the single-pass reading of an expression of Lean into a term of the core:
locals, natural number, character, string, and list literals, applications of constants by the
rules of the translator or by what the environment tells of the constant, applications of local
functions, positional functions with immediate pair destructuring, bindings, matches that take a
pair apart or match natural numbers by literals, and dependent choices whose branches ignore their
proofs, resolving types on demand inside {name}`Lean.MetaM` and refusing inside the active local
context so every refusal names the locals in scope.
-/

public section

namespace Translator.Lean

open Falkara

mutual

/-- Reads trailing arguments of an application in positional chunks, eta-expanding partial calls. -/
private def applyExtra (context : TermContext) (fuel : Nat) (expected : Option Lean.Expr)
    (cap : Nat) (head : Lean.Expr) (headTerm : Core.Term) (extra : List Lean.Expr) :
    Lean.MetaM Core.Term := do
  match fuel, extra with
  | 0, _ => refuse (.fuel head)
  | _, [] => return headTerm
  | fuel + 1, extra =>
    let headType ← Lean.Meta.inferType head
    let chunkArity := max 1 (← arityOf context.rules 64 headType)
    if extra.length < chunkArity then
      let applied := Lean.mkAppN head extra.toArray
      let expanded ← etaExpand context.rules (← Lean.Meta.inferType applied) applied
        (chunkArity - extra.length)
      return ← termOf context fuel expected expanded cap
    let chunk := extra.take chunkArity
    let parameters ← parameterAritiesOf context.rules 64 headType
    let terms ← ((chunk.zip (← domainsOf chunk headType))).zipIdx.mapM
      fun ((argument, domain), index) ↦
        termOf context fuel domain argument ((parameters[index]?.map (·.2)).getD 0)
    let applied := Lean.mkAppN head chunk.toArray
    applyExtra context fuel expected cap applied (.call headTerm terms) (extra.drop chunkArity)

/-- Folds leading pair destructuring matches on any binder of the stage into its pattern, then
translates the lambda body and codomain type on demand. -/
private def finishLambda (context : TermContext) (fuel : Nat) (expected : Option Lean.Expr)
    (fvars : List Lean.FVarId) (binders : List PendingBinder) (expression source : Lean.Expr) :
    Lean.MetaM Core.Term := do
  match fuel with
  | 0 => refuse (.fuel source)
  | fuel + 1 =>
    let pair ← matchPair? context.rules fuel expression
    if let some (.fvar id, leaves, count, alternative) := pair then
      if binders.any fun binder ↦ binder.fvar == id && binder.pair.isNone then
        let folded ← Lean.Meta.lambdaBoundedTelescope alternative count fun components inner ↦ do
          let some components := components.mapM (·.fvarId?) | return none
          unless components.size == count do return none
          if inner.containsFVar id then return none
          let pattern := leaves.named (← components.mapM (·.getUserName))
          let updated := binders.map fun binder ↦
            if binder.fvar == id then { binder with pair := some pattern } else binder
          return some (← finishLambda context fuel expected (components.toList ++ fvars) updated
            inner source)
        if let some term := folded then return term
    let body ← termOf context fuel expected expression
    let codomain ← match expected.filter fun type ↦ fvars.all (!type.containsFVar ·) with
      | some type => context.typeOf type
      | none => pure none
    let ordered := binders.reverse
    let alone := ordered.length == 1
    return .lambda (← ordered.mapM (toCoreBinder context alone source)) body codomain

/-- Peels {lit}`remaining` binders of one positional function stage, eta-expanding a short body. -/
private def translateLambda (context : TermContext) (fuel remaining : Nat)
    (expected : Option Lean.Expr) (fvars : List Lean.FVarId) (binders : List PendingBinder)
    (expression source : Lean.Expr) : Lean.MetaM Core.Term := do
  match fuel, remaining with
  | 0, _ => refuse (.fuel source)
  | fuel + 1, 0 => finishLambda context fuel expected fvars binders expression source
  | fuel + 1, remaining + 1 =>
    match expression with
    | .lam name domain body binderInfo =>
      Lean.Meta.withLocalDecl name binderInfo domain fun parameter ↦ do
        let codomain := match ← expected.bindM (unfoldFunction? context.rules) with
          | some (.forallE _ _ result _) => some (result.instantiate1 parameter)
          | _ => none
        let id := parameter.fvarId!
        translateLambda context fuel remaining codomain (id :: fvars)
          ({ fvar := id, name, domain, used := body.hasLooseBVar 0 } :: binders)
          (body.instantiate1 parameter) source
    | _ =>
      let expanded ← etaExpand context.rules (← expected.getDM (Lean.Meta.inferType expression))
        expression (remaining + 1)
      if expanded != expression then
        translateLambda context fuel (remaining + 1) expected fvars binders expanded source
      else finishLambda context fuel expected fvars binders expression source

/-- Translates an expression of Lean directly into a term of the core at the expected type,
throwing a refusal rendered in the active local context where the expression has no core term. -/
def termOf (context : TermContext) :
    Nat → Option Lean.Expr → Lean.Expr → (cap : Nat := 0) → Lean.MetaM Core.Term
  | 0, _, expression, _ => refuse (.fuel expression)
  | fuel + 1, expected, expression, cap => do
    let rules := context.rules
    if cap > 0 && !expression.isLambda && !expression.isLet then
      let actualType ← Lean.Meta.inferType expression
      if (← arityOf rules 64 actualType) != cap then
        let expanded ← etaExpand rules (expected.getD actualType) expression cap
        if expanded != expression then return ← termOf context fuel expected expanded cap
    match expression with
    | .fvar binder => return .bound (← binder.getUserName).toString
    | .lit (.strVal value) => return .text value
    | .lit (.natVal _) => refuse (.noTestExpression expression)
    | .mdata _ annotated => termOf context fuel expected annotated cap
    | .lam .. =>
      let arity ← if cap > 0 then pure cap else do
        pure (max 1 (← arityOf rules 64 (← expected.getDM (Lean.Meta.inferType expression))))
      translateLambda context fuel arity expected [] [] expression expression
    | .letE name type value body _ =>
      if name.hasMacroScopes then refuse (.unnamedBinder expression)
      let boundValue ← termOf context fuel (some type) value
      Lean.Meta.withLetDecl name type value fun binding ↦ do
        return .bind name.toString boundValue
          (← termOf context fuel expected (body.instantiate1 binding) cap)
    | _ =>
      let function := expression.getAppFn
      let arguments := expression.getAppArgs.toList
      let callRest := fun (count : Nat) ↦ do
        let head := Lean.mkAppN function (arguments.take count).toArray
        applyExtra context fuel expected cap head (← termOf context fuel none head)
          (arguments.drop count)
      let .const name _ := function
        | if expression.isApp then callRest 0 else refuse (.noTestExpression expression)
      if let some choice ← matchLiterals? rules expression then
        return ← termOf context fuel expected choice cap
      if let some (pair, leaves, count, alternative) ← matchPair? rules fuel expression then
        let .fvar pairId := pair.consumeMData | refuse (.unboundPattern expression)
        let pairName := (← pairId.getUserName).toString
        let destructured ← Lean.Meta.lambdaBoundedTelescope alternative count
          fun components body ↦ do
            let some components := components.mapM (·.fvarId?) | return none
            unless components.size == count do return none
            let pattern := leaves.named (← components.mapM (·.getUserName))
            let inner ← termOf context fuel expected body cap
            let pieces := pattern.componentsOf (.bound pairName)
            if pieces.any (·.1.toString == pairName) then refuse (.unboundPattern expression)
            return some (← pieces.foldrM (init := inner) fun (component, value) rest ↦ do
              if !inner.mentions component.toString then return rest
              if component.hasMacroScopes then refuse (.unnamedBinder expression)
              return .bind component.toString value rest)
        if let some term := destructured then return term
      let information ← Lean.Meta.getFunInfoNArgs function arguments.length
      let explicit := (List.range arguments.length).map fun index ↦
        (information.paramInfo[index]?.map (·.isExplicit)).getD true
      let domain := domainOf arguments
      let rule := Translation.ruleOf? rules name arguments.length domain
      if rule.any (·.action == .unfold) then
        if let some unfolded ← Lean.Meta.unfoldDefinition? expression then
          return ← termOf context fuel expected unfolded.headBeta cap
      if rule.isNone then
        if let some prefixRule := rules.find? fun candidate ↦
            candidate.constant == name && candidate.arity < arguments.length &&
              Translation.ruleOf? rules name candidate.arity domain == some candidate then
          return ← callRest prefixRule.arity
        if let some primitiveRule := rules.find? fun candidate ↦
            candidate.constant == name && arguments.length < candidate.arity &&
              candidate.action matches .primitive _ &&
              (candidate.domain == .every || candidate.domain == domain) then
          let expanded ← etaExpand rules (← Lean.Meta.inferType expression) expression
            (primitiveRule.arity - arguments.length)
          if expanded != expression then return ← termOf context fuel expected expanded cap
      let declared ← Lean.Meta.inferType function
      let parameters ← parameterAritiesOf rules 64 declared
      let head ← if rule.isNone then headOf context.packageNamespace name expected arguments
        else pure .plain
      if head matches .function _ false then
        let missing := parameters.countP (·.1) - explicit.count true
        if explicit.contains true && missing > 0 then
          let expanded ← etaExpand rules (← Lean.Meta.inferType expression) expression missing
          return ← termOf context fuel expected expanded cap
        if arguments.length > parameters.length && !parameters.isEmpty then
          return ← callRest parameters.length
      if let .projection _ count := head then
        if arguments.length > count + 1 then return ← callRest (count + 1)
      applicationOf context fuel expected cap expression rule head
        (← domainsOf arguments declared) parameters explicit
        fun expected argument cap ↦ termOf context fuel expected argument cap

end

end Translator.Lean