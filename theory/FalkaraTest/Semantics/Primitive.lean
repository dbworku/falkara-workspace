module

meta import Lean.Meta.Basic
meta import Translation.Rule
public import Semantics.Primitive
import Translation.Rules

/-!
# Primitive

The module defines the checks of the meaning of the primitives against the rules of the
translation: for every rule that reads a constant of Lean as a primitive, a theorem states that the
constant, applied to every argument that the rule takes and at the domain of the rule, is the
value that the primitive means, and the kernel of Lean closes it by definition. A check fails for
every rule of a primitive that no such theorem proves, and for every theorem of the module that
proves no rule, so no rule of a primitive is added without its proof.

## Implementation Notes

A theorem proves a rule where its equation has the meaning of the primitive of the rule on the left,
lowered from its universe where the primitive has fixed types, and on the right the constant of the
rule applied to as many arguments as the rule takes, under the parameters of a function, with a
first argument that the domain of the rule admits: a type parameter of the theorem at a parameter, a
type that the constant of the rule heads at that constant, and any at every first argument. The
proof is {name}`rfl`, which the check holds as well, but for a choice by a decided proposition,
which means the choice by the boolean that decides the proposition, so its theorem applies the
meaning to that boolean and the proof is {name (full := Bool.cond_decide)}`cond_decide`.

A theorem quantifies over every type and every monad that the rule admits, and takes the instance
that Lean synthesizes at them, so it says nothing of a term that applies the constant with another
instance.

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

public section

namespace Translator.Core.Primitive

universe u

/-- The rational number of a natural number literal is the cast of the literal, $`n`. -/
theorem denote_rationalLiteral :
    (denote.{u} .rationalLiteral).down = fun n : ℕ ↦ (OfNat.ofNat n : Rat) :=
  rfl

/-- The negation of a rational number is the negation of Lean, $`-x`. -/
theorem denote_rationalNegate : (denote.{u} .rationalNegate).down = fun x : Rat ↦ -x :=
  rfl

/-- The sum of two rational numbers is the sum of Lean, $`x + y`. -/
theorem denote_rationalAdd : (denote.{u} .rationalAdd).down = fun x y : Rat ↦ x + y :=
  rfl

/-- The difference of two rational numbers is the difference of Lean, $`x - y`. -/
theorem denote_rationalSubtract : (denote.{u} .rationalSubtract).down = fun x y : Rat ↦ x - y :=
  rfl

/-- The product of two rational numbers is the product of Lean, $`x y`. -/
theorem denote_rationalMultiply : (denote.{u} .rationalMultiply).down = fun x y : Rat ↦ x * y :=
  rfl

/-- The option that holds a value is the option of Lean that holds it. -/
theorem denote_optionSome (α : Type u) : denote .optionSome α = fun a ↦ Option.some a :=
  rfl

/-- The option that holds no value is the empty option of Lean. -/
theorem denote_optionNone (α : Type u) : denote .optionNone α = Option.none :=
  rfl

/-- The map of a stream is the map of the streams of Mathlib. -/
theorem denote_streamMap (α β : Type u) : denote .streamMap α β = fun f s ↦ Stream'.map f s :=
  rfl

/-- The map of a sequence is the map of the sequences of Mathlib. -/
theorem denote_sequenceMap (α β : Type u) :
    denote .sequenceMap α β = fun f s ↦ Stream'.Seq.map f s :=
  rfl

/-- The pairwise map of two streams is the zip of the streams of Mathlib. -/
theorem denote_streamZip (α β δ : Type u) :
    denote .streamZip α β δ = fun f s t ↦ Stream'.zip f s t :=
  rfl

/-- The stream of an element followed by a stream is the cons of the streams of Mathlib. -/
theorem denote_streamCons (α : Type u) : denote .streamCons α = fun a s ↦ Stream'.cons a s :=
  rfl

/-- The stream after its first element is the tail of the streams of Mathlib. -/
theorem denote_streamTail (α : Type u) : denote .streamTail α = fun s ↦ Stream'.tail s :=
  rfl

/-- The first element and the rest of a sequence are the destructor of the sequences of
Mathlib. -/
theorem denote_sequenceDestruct (α : Type u) :
    denote .sequenceDestruct α = fun s ↦ Stream'.Seq.destruct s :=
  rfl

/-- The stream that repeats a value is the constant stream of Mathlib. -/
theorem denote_streamConst (α : Type u) : denote .streamConst α = fun a ↦ Stream'.const a :=
  rfl

/-- The sequence without elements is the empty sequence of Mathlib. -/
theorem denote_sequenceNil (α : Type u) : denote .sequenceNil α = Stream'.Seq.nil :=
  rfl

/-- The sequence of an element followed by a sequence is the cons of the sequences of Mathlib. -/
theorem denote_sequenceCons (α : Type u) :
    denote .sequenceCons α = fun a s ↦ Stream'.Seq.cons a s :=
  rfl

/-- The map of an option is the map of the options of Lean. -/
theorem denote_optionMap (α β : Type u) : denote .optionMap α β = fun f o ↦ Option.map f o :=
  rfl

/-- The unfold of a stream is the corecursor of the streams of Mathlib. -/
theorem denote_streamUnfold (α β : Type u) :
    denote .streamUnfold α β = fun f a ↦ Stream'.corec' f a :=
  rfl

/-- The unfold of a sequence is the corecursor of the sequences of Mathlib. -/
theorem denote_sequenceUnfold (α β : Type u) :
    denote .sequenceUnfold α β = fun f b ↦ Stream'.Seq.corec f b :=
  rfl

/-- The right summand of a sum as an option is the right projection of the sums of Lean. -/
theorem denote_sumGetRight (α β : Type u) :
    denote .sumGetRight α β = fun s ↦ Sum.getRight? s :=
  rfl

/-- The sum that is its right summand is the right injection of the sums of Lean. -/
theorem denote_sumRight (α β : Type u) : denote .sumRight α β = fun b ↦ Sum.inr b :=
  rfl

/-- The sum that is its left summand is the left injection of the sums of Lean. -/
theorem denote_sumLeft (α β : Type u) : denote .sumLeft α β = fun a ↦ Sum.inl a :=
  rfl

/-- The map of the right summand of a sum is the map of the functor of the sums, $`f <$> s`. -/
theorem denote_sumMap (ε α β : Type u) : denote .sumMap ε α β = fun f s ↦ f <$> s :=
  rfl

/-- The accumulating map of a stream is the accumulating map of the theory. -/
theorem denote_streamMapAccum (σ α β : Type u) :
    denote .streamMapAccum σ α β = fun step s xs ↦ Stream'.mapAccum step s xs :=
  rfl

/-- The scan of a stream is the scan of the theory. -/
theorem denote_streamScan (σ α : Type u) :
    denote .streamScan σ α = fun step s xs ↦ Stream'.scanl step s xs :=
  rfl

/-- The computation of a monad that gives a value is the value of the monad, $`\mathrm{pure}\,a`. -/
theorem denote_monadPure (m : Type u → Type u) [Monad m] (α : Type u) :
    denote .monadPure m α = fun a ↦ (pure a : m α) :=
  rfl

/-- The computation of a reader that gives a value is the value of the reader,
$`\mathrm{pure}\,a`. -/
theorem denote_monadPure_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α : Type u) :
    denote .monadPure (ReaderT ρ n) α = fun a ↦ (pure a : ReaderT ρ n α) :=
  rfl

/-- The map of a computation of a monad is the map of the monad, $`f <$> x`. -/
theorem denote_monadMap (m : Type u → Type u) [Monad m] (α β : Type u) :
    denote .monadMap m α β = fun f x ↦ f <$> x :=
  rfl

/-- The map of a computation of a reader is the map of the reader, $`f <$> x`. -/
theorem denote_monadMap_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α β : Type u) :
    denote .monadMap (ReaderT ρ n) α β = fun f (x : ReaderT ρ n α) ↦ f <$> x :=
  rfl

/-- The bind of a computation of a monad is the bind of the monad, $`x >>= f`. -/
theorem denote_monadBind (m : Type u → Type u) [Monad m] (α β : Type u) :
    denote .monadBind m α β = fun x f ↦ x >>= f :=
  rfl

/-- The bind of a computation of a reader is the bind of the reader, $`x >>= f`. -/
theorem denote_monadBind_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α β : Type u) :
    denote .monadBind (ReaderT ρ n) α β = fun (x : ReaderT ρ n α) f ↦ x >>= f :=
  rfl

/-- The binary map of two computations of a monad is the binary map of the theory. -/
theorem denote_monadMap₂ (m : Type u → Type u) [Monad m] (α β γ : Type u) :
    denote .monadMap₂ m α β γ = fun f x y ↦ Applicative.map₂ f x y :=
  rfl

/-- The binary map of two computations of a reader is the binary map of the theory. -/
theorem denote_monadMap₂_readerT (ρ : Type u) (n : Type u → Type u) [Monad n] (α β γ : Type u) :
    denote .monadMap₂ (ReaderT ρ n) α β γ =
      fun f (x : ReaderT ρ n α) y ↦ Applicative.map₂ f x y :=
  rfl

/-- The computation that fails with a value is the failure of Lean, $`\mathrm{throw}\,e`. -/
theorem denote_computationFail (ε : Type u) (m : Type u → Type u) [MonadExcept ε m]
    (α : Type u) : denote .computationFail ε m α = fun e ↦ (throw e : m α) :=
  rfl

/-- The value that an option holds, or a default, is the getter of the options of Lean. -/
theorem denote_optionGetD (α : Type u) : denote .optionGetD α = fun o a ↦ Option.getD o a :=
  rfl

/-- The checked quotient of two rational numbers is the checked quotient of the theory. -/
theorem denote_rationalDivide : (denote.{u} .rationalDivide).down = fun x y ↦ Rat.div? x y :=
  rfl

/-- The quotient of two rational numbers is the division of Mathlib, $`x / y`, which is 0 where $`y`
is 0. -/
theorem denote_rationalQuotient : (denote.{u} .rationalQuotient).down = fun x y : Rat ↦ x / y :=
  rfl

/-- The lesser of two rational numbers is the minimum of Mathlib. -/
theorem denote_rationalMinimum : (denote.{u} .rationalMinimum).down = fun x y : Rat ↦ min x y :=
  rfl

/-- The greater of two rational numbers is the maximum of Mathlib. -/
theorem denote_rationalMaximum : (denote.{u} .rationalMaximum).down = fun x y : Rat ↦ max x y :=
  rfl

/-- Whether a rational number is less than another is the order of Lean, $`x < y`. -/
theorem denote_rationalLessThan : (denote.{u} .rationalLessThan).down = fun x y : Rat ↦ x < y :=
  rfl

/-- Whether a rational number is at most another is the order of Lean, $`x ≤ y`. -/
theorem denote_rationalLessEqual : (denote.{u} .rationalLessEqual).down = fun x y : Rat ↦ x ≤ y :=
  rfl

/-- Whether two rational numbers are equal is their equality, $`x = y`. -/
theorem denote_rationalEquals : (denote.{u} .rationalEquals).down = fun x y : Rat ↦ x = y :=
  rfl

/-- The disjunction of two booleans is the disjunction of Lean. -/
theorem denote_booleanOr : (denote.{u} .booleanOr).down = fun a b ↦ a || b :=
  rfl

/-- The choice of two values by a boolean is {name}`cond` of Lean. -/
theorem denote_booleanCond (α : Type u) : denote .booleanCond α = fun c x y ↦ cond c x y :=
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

/-- The binary map of two options is the binary map of the options of Mathlib. -/
theorem denote_optionMap₂ (α β γ : Type u) :
    denote .optionMap₂ α β γ = fun f a b ↦ Option.map₂ f a b :=
  rfl

/-- The unfold of a stream in a monad is the unfold of the theory. -/
theorem denote_monadicStreamUnfold (m : Type u → Type u) [Monad m] (σ β : Type u) :
    denote .monadicStreamUnfold m σ β =
      fun step s ↦ Falkara.Simulation.MonadicStream.unfold step s :=
  rfl

/-- The unfold of a stream in a monad until the step gives none is the unfold of the theory. -/
theorem denote_monadicStreamUnfoldOption (m : Type u → Type u) [Monad m] (σ β : Type u) :
    denote .monadicStreamUnfoldOption m σ β =
      fun step s ↦ Falkara.Simulation.MonadicStream.unfoldOption step s :=
  rfl

/-- The accumulating map of a stream in a monad is the accumulating map of the theory. -/
theorem denote_monadicStreamMapAccum (m : Type u → Type u) [Monad m] (σ α β : Type u) :
    denote .monadicStreamMapAccum m σ α β =
      fun step s xs ↦ Falkara.Simulation.MonadicStream.mapAccum step s xs :=
  rfl

/-- The scan of a stream in a monad is the scan of the theory. -/
theorem denote_monadicStreamScan (m : Type u → Type u) [Monad m] (σ α : Type u) :
    denote .monadicStreamScan m σ α =
      fun step s xs ↦ Falkara.Simulation.MonadicStream.scan step s xs :=
  rfl

/-- The map of a stream in a monad is the map of the theory. -/
theorem denote_monadicStreamMap (m : Type u → Type u) [Monad m] (α β : Type u) :
    denote .monadicStreamMap m α β = fun f s ↦ Falkara.Simulation.MonadicStream.map f s :=
  rfl

/-- The unfold of a resumption is the corecursor of the theory. -/
theorem denote_resumptionUnfold (α β σ : Type u) :
    denote .resumptionUnfold α β σ = fun step s ↦ Falkara.Simulation.Resumption.corec step s :=
  rfl

/-- The unfold of a resumption in a monad is the unfold of the theory. -/
theorem denote_monadicResumptionUnfold (m : Type u → Type u) [Monad m] (α β σ : Type u) :
    denote .monadicResumptionUnfold m α β σ =
      fun step s ↦ Falkara.Simulation.MonadicResumption.unfold step s :=
  rfl

/-- The outputs of a resumption are the outputs of the theory. -/
theorem denote_resumptionOutputs (α β : Type u) :
    denote .resumptionOutputs α β = fun r ↦ Falkara.Simulation.Resumption.outputs r :=
  rfl

/-- The outputs of a resumption in a monad are the outputs of the theory. -/
theorem denote_monadicResumptionOutputs (m : Type u → Type u) [Monad m] (α β : Type u) :
    denote .monadicResumptionOutputs m α β =
      fun r ↦ Falkara.Simulation.MonadicResumption.outputs r :=
  rfl

/-- The boolean that holds is the true of Lean. -/
theorem denote_booleanTrue : (denote.{u} .booleanTrue).down = true :=
  rfl

/-- The boolean that does not hold is the false of Lean. -/
theorem denote_booleanFalse : (denote.{u} .booleanFalse).down = false :=
  rfl

/-- The characters of a string are the list of the characters of Lean. -/
theorem denote_stringCharacters : (denote.{u} .stringCharacters).down = fun s ↦ String.toList s :=
  rfl

/-- The string of a list of characters is the string of Lean of the list. -/
theorem denote_stringOfCharacters :
    (denote.{u} .stringOfCharacters).down = fun cs ↦ String.ofList cs :=
  rfl

/-- The number of the elements of a list is the length of the lists of Lean. -/
theorem denote_arrayLength (α : Type u) : denote .arrayLength α = fun l ↦ List.length l :=
  rfl

/-- Whether a natural number is at most another is the order of the natural numbers,
$`a \le b`. -/
theorem denote_naturalLessEqual :
    (denote.{u} .naturalLessEqual).down = fun a b : ℕ ↦ a ≤ b :=
  rfl

/-- Whether two booleans both hold is the conjunction of Lean, $`a \land b`. -/
theorem denote_booleanAnd : (denote.{u} .booleanAnd).down = fun a b ↦ a && b :=
  rfl

/-- Whether a boolean does not hold is the negation of Lean, $`\lnot a`. -/
theorem denote_booleanNot : (denote.{u} .booleanNot).down = fun a ↦ !a :=
  rfl

/-- The conjunction of two booleans is their infimum in the Boolean algebra of Mathlib,
$`a \sqcap b`, which the palette offers as And. -/
theorem denote_booleanAnd_inf : (denote.{u} .booleanAnd).down = fun a b ↦ a ⊓ b :=
  rfl

/-- The disjunction of two booleans is their supremum in the Boolean algebra of Mathlib,
$`a \sqcup b`, which the palette offers as Or. -/
theorem denote_booleanOr_sup : (denote.{u} .booleanOr).down = fun a b ↦ a ⊔ b :=
  rfl

/-- The negation of a boolean is its complement in the Boolean algebra of Mathlib, $`a^\complement`,
which the palette offers as Not. -/
theorem denote_booleanNot_compl : (denote.{u} .booleanNot).down = fun a ↦ aᶜ :=
  rfl

/-- Whether a boolean implies another is the Heyting implication of Mathlib, $`a \Rightarrow b`. -/
theorem denote_booleanImplies : (denote.{u} .booleanImplies).down = fun a b ↦ a ⇨ b :=
  rfl

/-- Whether exactly one of two booleans holds is the symmetric difference of Mathlib,
$`a \mathbin{\triangle} b`. -/
theorem denote_booleanExclusiveOr :
    (denote.{u} .booleanExclusiveOr).down = fun a b ↦ symmDiff a b :=
  rfl

/-- Whether two booleans are equivalent is the bi-implication of Mathlib, $`a \Leftrightarrow b`. -/
theorem denote_booleanEquivalent : (denote.{u} .booleanEquivalent).down = fun a b ↦ bihimp a b :=
  rfl

/-- Whether a boolean holds and another does not is the difference of Mathlib, $`a \setminus b`. -/
theorem denote_booleanDifference : (denote.{u} .booleanDifference).down = fun a b ↦ a \ b :=
  rfl

/-- Whether a predicate holds of every element of a list is the test of the lists of Lean. -/
theorem denote_arrayEvery (α : Type u) : denote .arrayEvery α = fun l p ↦ List.all l p :=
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

/-- Whether a boolean is an element of a list is the test of the lists of Lean. -/
theorem denote_arrayContains_bool : denote .arrayContains Bool = fun l a ↦ List.contains l a :=
  rfl

/-- The option of the first element of a list is the head of the lists of Lean. -/
theorem denote_arrayHead (α : Type u) : denote .arrayHead α = fun l ↦ List.head? l :=
  rfl

/-- The option of the last element of a list is the last element of the lists of Lean. -/
theorem denote_arrayLast (α : Type u) : denote .arrayLast α = fun l ↦ List.getLast? l :=
  rfl

/-- Whether an option holds a value of which a predicate holds is the test of the options of
Lean. -/
theorem denote_optionAny (α : Type u) : denote .optionAny α = fun p o ↦ Option.any p o :=
  rfl

/-- The elements of a list before the first of which a predicate does not hold are the prefix of
the lists of Lean. -/
theorem denote_arrayTakeWhile (α : Type u) :
    denote .arrayTakeWhile α = fun p l ↦ List.takeWhile p l :=
  rfl

/-- The map of a list is the map of the lists of Lean. -/
theorem denote_arrayMap (α β : Type u) : denote .arrayMap α β = fun f l ↦ List.map f l :=
  rfl

/-- The capital of a character is the capital of the characters of Lean. -/
theorem denote_characterToUpper : (denote.{u} .characterToUpper).down = fun c ↦ Char.toUpper c :=
  rfl

/-- Whether two characters are one is the equality of the characters of Lean, $`a = b`. -/
theorem denote_characterEquals : (denote.{u} .characterEquals).down = fun a b : Char ↦ a == b :=
  rfl

/-- Whether two characters differ is the inequality of the characters of Lean, $`a \ne b`. -/
theorem denote_characterNotEquals :
    (denote.{u} .characterNotEquals).down = fun a b : Char ↦ a != b :=
  rfl

/-- Whether two natural numbers are equal is the equality of the natural numbers, $`a = b`. -/
theorem denote_naturalEquals : (denote.{u} .naturalEquals).down = fun a b : ℕ ↦ a = b :=
  rfl

/-- Whether two natural numbers differ is the inequality of the natural numbers, $`a \ne b`. -/
theorem denote_naturalNotEquals : (denote.{u} .naturalNotEquals).down = fun a b : ℕ ↦ a ≠ b :=
  rfl

/-- Whether a natural number is less than another is the strict order of the natural numbers,
$`a < b`. -/
theorem denote_naturalLessThan : (denote.{u} .naturalLessThan).down = fun a b : ℕ ↦ a < b :=
  rfl

/-- The sum of two natural numbers is the sum of the natural numbers, $`a + b`. -/
theorem denote_naturalAdd : (denote.{u} .naturalAdd).down = fun a b : ℕ ↦ a + b :=
  rfl

/-- The difference of two natural numbers is the truncated difference of the natural numbers,
$`a - b`. -/
theorem denote_naturalSub : (denote.{u} .naturalSub).down = fun a b : ℕ ↦ a - b :=
  rfl

/-- The product of two natural numbers is the product of the natural numbers, $`a b`. -/
theorem denote_naturalMul : (denote.{u} .naturalMul).down = fun a b : ℕ ↦ a * b :=
  rfl

/-- The lesser of two natural numbers is their minimum, $`\min(a, b)`. -/
theorem denote_naturalMin : (denote.{u} .naturalMin).down = fun a b : ℕ ↦ min a b :=
  rfl

/-- The greater of two natural numbers is their maximum, $`\max(a, b)`. -/
theorem denote_naturalMax : (denote.{u} .naturalMax).down = fun a b : ℕ ↦ max a b :=
  rfl

/-- The left fold of a list is the left fold of the lists of Lean. -/
theorem denote_arrayFoldl (α β : Type u) : denote .arrayFoldl α β = fun f a l ↦ List.foldl f a l :=
  rfl

/-- A string followed by a character is the string with the character pushed onto its end. -/
theorem denote_stringPush : (denote.{u} .stringPush).down = fun s c ↦ String.push s c :=
  rfl

end Translator.Core.Primitive

open Lean Meta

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
  let unproved := rules.filterMap fun (rule, word) ↦
    if proofs.any (proves (rule, word) ·.2) then none
    else some s!"the rule of `{rule.constant}` at {rule.arity} arguments as {word} has no proof"
  let stray := proofs.filterMap fun (name, proof) ↦
    if rules.any (proves · proof) then none else some s!"`{name}` proves no rule"
  return unproved ++ stray
