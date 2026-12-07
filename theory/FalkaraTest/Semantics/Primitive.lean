module

meta import Lean.Meta.Basic
meta import Translation.Rule
public import Semantics.Primitive
import Translation.Rules

/-!
# Primitive

The module defines the checks of the meaning of the primitives against the rules of the
translation: for every rule that reads a constant of Lean as a primitive, the constant, applied to
every argument that the rule takes and at the domain of the rule, is the value that the primitive
means, which the kernel of Lean decides by definition or a theorem of the module proves. A check
fails for every rule of a primitive that neither proves, and for every theorem of the module that
proves no rule, so no rule of a primitive is added without its proof.

## Implementation Notes

The kernel decides a rule where the meaning of the primitive, lowered from its universe where the
primitive has fixed types, under its parameters, is by definition the constant of the rule applied
to as many arguments as the rule takes: its explicit arguments are the parameters of the meaning
that are no types and no instances, in order, its other arguments follow by unification and by the
instances that Lean synthesizes, and its first argument is one that the domain of the rule admits: a
parameter at a parameter, a type that the constant of the rule heads at that constant, and any at
every first argument.

A theorem proves a rule where its equation has the meaning of the primitive on the left and on the
right the constant of the rule applied to as many arguments as the rule takes, under the parameters
of a function, with a first argument that the domain of the rule admits, as the kernel decides it. A
theorem states a rule that the kernel does not decide by its own reading: a rule at a type that
heads no parameter of the meaning, the operations of a monad at {name}`ReaderT` and the test of a
list at {name}`String`, {name}`Char`, {name}`Nat`, and {name}`Bool`, the element of an array by its
index, whose meaning takes the default of the type of the elements, which the instance of
{name}`Inhabited` gives to the constant, as an argument, and a choice by a decided proposition,
which means the choice by the boolean that decides the proposition, so its theorem applies the
meaning to that boolean and the proof is {name (full := Bool.cond_decide)}`cond_decide`.

The meaning quantifies over every type and every monad that the rule admits, and takes the instance
that Lean synthesizes at them, so a check says nothing of a term that applies the constant with
another instance.

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

public section

namespace Translator.Core.Primitive

universe u

/-- The computation of a reader that gives a value is the value of the reader,
$`\mathrm{pure}\,a`. -/
theorem denote_monadPure_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α : Type u) :
    denote .monadPure (ReaderT ρ n) α = fun a ↦ (pure a : ReaderT ρ n α) :=
  rfl

/-- The map of a computation of a reader is the map of the reader, $`f <$> x`. -/
theorem denote_monadMap_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α β : Type u) :
    denote .monadMap (ReaderT ρ n) α β = fun f (x : ReaderT ρ n α) ↦ f <$> x :=
  rfl

/-- The bind of a computation of a reader is the bind of the reader, $`x >>= f`. -/
theorem denote_monadBind_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α β : Type u) :
    denote .monadBind (ReaderT ρ n) α β = fun (x : ReaderT ρ n α) f ↦ x >>= f :=
  rfl

/-- The binary map of two computations of a reader is the binary map of the theory. -/
theorem denote_monadMap₂_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α β γ : Type u) :
    denote .monadMap₂ (ReaderT ρ n) α β γ =
      fun f (x : ReaderT ρ n α) y ↦ Applicative.map₂ f x y :=
  rfl

/-- The choice of two values by the boolean that decides a proposition is the choice by the
proposition, {name}`ite` of Lean,
$`\mathrm{cond}(\mathrm{decide}(p), x, y) = \mathrm{ite}(p, x, y)`. -/
theorem denote_booleanCond_ite (α : Type u) (p : Prop) [Decidable p] (x y : α) :
    denote .booleanCond α (decide p) x y = ite p x y :=
  Bool.cond_decide p x y

/-- The choice of two values by the boolean that decides a proposition is the choice by the
proposition whose branches take its proof and never use it, {name}`dite` of Lean,
$`\mathrm{cond}(\mathrm{decide}(p), x, y) = \mathrm{dite}(p, h \mapsto x, h \mapsto y)`. -/
theorem denote_booleanCond_dite (α : Type u) (p : Prop) [Decidable p] (x y : α) :
    denote .booleanCond α (decide p) x y = dite p (fun _ ↦ x) (fun _ ↦ y) :=
  Bool.cond_decide p x y

/-- The element of an array by its index at the default of the type of its elements is the element
that Lean gives, the default beyond the end of the array, $`\mathrm{getD}(xs, i, d) = xs[i]!`. -/
theorem denote_arrayGet_default (α : Type u) [Inhabited α] (xs : Array α) (i : ℕ) :
    denote .arrayGet α xs i default = xs[i]! :=
  rfl

/-- Whether a string is an element of a list is the test of the lists of Lean. -/
theorem denote_arrayContains_string :
    denote .arrayContains String = fun l a ↦ List.contains l a :=
  rfl

/-- Whether a character is an element of a list is the test of the lists of Lean. -/
theorem denote_arrayContains_char : denote .arrayContains Char = fun l a ↦ List.contains l a :=
  rfl

/-- Whether a natural number is an element of a list is the test of the lists of Lean. -/
theorem denote_arrayContains_nat : denote .arrayContains ℕ = fun l a ↦ List.contains l a :=
  rfl

end Translator.Core.Primitive

open Lean Meta

/-- Tells whether the kernel of Lean decides by definition that the constant of a rule is the
meaning of its primitive, applied as the notes of the module state. -/
private meta def decidedByKernel (rule : Falkara.Translation.Rule)
    (primitive : Translator.Core.Primitive) : MetaM Bool := do
  let meaning := mkApp (mkConst ``Translator.Core.Primitive.denote [.param `u])
    (mkConst (.str ``Translator.Core.Primitive primitive.word))
  let meaning ← if (← whnf (← inferType meaning)).isAppOf ``ULift then
    mkAppM ``ULift.down #[meaning] else pure meaning
  forallTelescope (← whnf (← inferType meaning)) fun parameters result ↦ do
    let values ← parameters.filterM fun parameter ↦ do
      let type ← inferType parameter
      let isType ← forallTelescope type fun _ body ↦ pure body.isSort
      return !isType && (← isClass? type).isNone
    let information ← getConstInfo rule.constant
    let levels ← information.levelParams.mapM fun _ ↦ mkFreshLevelMVar
    let (arguments, binders, type) ← forallMetaTelescopeReducing
      (information.type.instantiateLevelParams information.levelParams levels) (some rule.arity)
    let explicit := (arguments.zip binders).filterMap fun (argument, binder) ↦
      if binder.isExplicit then some argument else none
    unless arguments.size == rule.arity && explicit.size == values.size &&
        (← isDefEq type result) do
      return false
    for (argument, value) in explicit.zip values do
      unless ← isDefEq argument value do return false
    for (argument, binder) in arguments.zip binders do
      if binder.isInstImplicit && !(← argument.mvarId!.isAssigned) then
        let some synthesized ← synthInstance? (← instantiateMVars (← inferType argument))
          | return false
        unless ← isDefEq argument synthesized do return false
    let applied ← instantiateMVars (mkAppN (mkConst rule.constant levels) arguments)
    let admitted := match rule.domain, applied.getAppArgs[0]?.map Expr.getAppFn with
      | Falkara.Translation.Domain.every, _ => true
      | .parameter, some (.fvar _) => true
      | .constant domain, some (.const head _) => head == domain
      | _, _ => false
    if applied.hasMVar || !admitted then return false
    let left ← mkLambdaFVars parameters (mkAppN meaning parameters)
    return (Kernel.isDefEq (← getEnv) {} left (← mkLambdaFVars parameters applied)).toBool

/-- info: [] -/
#guard_msgs in
#eval show MetaM (List String) from do
  let environment ← getEnv
  let rules := (Falkara.Translation.rulesOf environment).filterMap fun rule ↦
    match rule.action with
    | .primitive primitive => some (rule, primitive.word)
    | _ => none
  -- Every theorem of the module by the primitive, the constant, the number of arguments, and the
  -- domain that it proves, where it proves one by `rfl`.
  let proofs ← environment.constants.map₂.toList.filterMapM fun (name, info) ↦ do
    let .thmInfo declaration := info | return none
    forallTelescope declaration.type fun _ statement ↦ do
      let some (_, left, right) := statement.eq? | return some (name, none)
      let left := if left.isAppOf ``ULift.down then left.appArg! else left
      let .const (.str _ word) _ := left.getArg! 0 | return some (name, none)
      let byReflexivity ← lambdaTelescope declaration.value fun _ proof ↦
        return proof.isAppOf ``rfl || proof.isAppOf ``Eq.refl ||
          proof.isAppOf ``Bool.cond_decide
      if !left.isAppOf ``Translator.Core.Primitive.denote || !byReflexivity then
        return some (name, none)
      lambdaTelescope right fun _ body ↦ do
        let some constant := body.getAppFn.constName? | return some (name, none)
        let domain := match body.getAppArgs[0]? with
          | some argument =>
            if argument.isFVar then Falkara.Translation.Domain.parameter
            else match argument.getAppFn.constName? with
              | some head => .constant head
              | none => .every
          | none => .every
        return some (name, some (word, constant, body.getAppNumArgs, domain))
  let proves := fun ((rule : Falkara.Translation.Rule), word) (proof : Option _) ↦
    match proof with
    | some (proved, constant, arity, domain) =>
      proved == word && constant == rule.constant && arity == rule.arity &&
        (rule.domain == .every || rule.domain == domain)
    | none => false
  let unproved ← rules.filterMapM fun (rule, word) ↦ do
    if proofs.any (proves (rule, word) ·.2) then return none
    let .primitive primitive := rule.action | return none
    if ← decidedByKernel rule primitive then return none
    return some s!"the rule of `{rule.constant}` at {rule.arity} arguments as {word} has no proof"
  let stray := proofs.filterMap fun (name, proof) ↦
    if rules.any (proves · proof) then none else some s!"`{name}` proves no rule"
  return unproved ++ stray
