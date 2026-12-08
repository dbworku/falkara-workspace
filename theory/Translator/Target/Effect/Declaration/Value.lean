/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Target.Effect.Declaration.Name

public import Core.Term.Simplification

/-!
# Value

The module defines the expressions of TypeScript that a value of the core and a law of a class of
functors take in Effect: a float written exactly, a value by its initializer, a morphism of a law,
and the predicate of a law.

## Implementation Notes

A rational number takes {lit}`Rational.makeUnsafe` of Effect, which throws only on a denominator of
0, as a rational number of Lean has a positive denominator.
-/

@[expose] public section

namespace Translator.Effect

/-- Gives the expression of TypeScript that writes a float exactly: the decimal digits of its
magnitude, which every binary fraction has, or the conversion of the big integer of its magnitude
by {lit}`Number` where the magnitude is an integer beyond $`2^{53}`, as Oxlint refuses a literal
whose digits the number loses, after {lit}`-` where its sign is set, and the property of
{lit}`Number` that holds an infinity or NaN. -/
def floatOf (value : Float) : TypeScript.Expression :=
  let bits := value.toBits.toNat
  let exponent := bits / 2 ^ 52 % 2 ^ 11
  let fraction := bits % 2 ^ 52
  let number := TypeScript.Expression.member (.symbol (.global "Number"))
  if exponent == 2047 && fraction != 0 then number "NaN" else
  let magnitude := if exponent == 2047 then number "POSITIVE_INFINITY" else
    let mantissa := if exponent == 0 then fraction else fraction + 2 ^ 52
    if mantissa == 0 then .numeral 0 0 else
    -- The magnitude is the mantissa, rid of its factors of 2, times the rest of a power of 2.
    let twos := ((List.range 53).find? fun twos ↦ mantissa % 2 ^ (twos + 1) != 0).getD 0
    let power := ((max exponent 1 : Nat) : Int) - 1075 + twos
    let odd := mantissa / 2 ^ twos
    if power < 0 then .numeral (odd * 5 ^ power.natAbs) power
    else if odd * 2 ^ power.toNat ≤ 2 ^ 53 then .numeral (odd * 2 ^ power.toNat) 0
    else .call (.symbol (.global "Number")) [.literal (.bigInt (odd * 2 ^ power.toNat))]
  if bits < 2 ^ 63 then magnitude else .unary .negate magnitude

/-- Gives the expression of TypeScript that writes a value of the core, a rational number by
{lit}`Rational.fromBigInt` or {lit}`Rational.makeUnsafe`, a structure by its constructor with a
value for every field, the constructor of the module being written unless a constructor is given,
as a test names it in the module of the package, a pair as a tuple, a list as an array, a boolean
and a natural number as their literals, an integer as its literal after {lit}`-` where it is
negative, a float by {name}`floatOf`, an array of bytes or of floats by {lit}`Uint8Array.from` or
{lit}`Float64Array.from` of the array of its elements, and a character and a string as a string. -/
def initializerOf (value : Core.Value)
    (constructorOf : Core.Reference → TypeScript.Expression :=
      fun declaration ↦ .identifier (constructorNameOf declaration)) :
    TypeScript.Expression :=
  match value with
  | .rational numerator 1 =>
    .call (.symbol (.effect "Rational" "fromBigInt")) [.literal (.bigInt numerator)]
  | .rational numerator denominator =>
    .call (.symbol (.effect "Rational" "makeUnsafe"))
      [.literal (.bigInt numerator), .literal (.bigInt denominator)]
  | .structure declaration fields =>
    .call (constructorOf declaration) [.object (initializersOf fields)]
  | .pair first second =>
    .array [initializerOf first constructorOf, initializerOf second constructorOf]
  | .array elements =>
    match elements.mapM (fun | .character c => some c | _ => none) with
    | some (c :: cs) => .call (.member (.symbol (.global "Array")) "from")
        [.literal (.string (String.ofList (c :: cs)))]
    | _ =>
      let words := elements.mapM fun | .string s => some s | _ => none
      match words with
      | some names =>
        if names.length ≥ 8 && names.all (fun name ↦ !name.isEmpty && !name.contains ' ') then
          .call (.member (.literal (.string (" ".intercalate names))) "split") [.literal (.string " ")]
        else .array (elementsOf elements)
      | none => .array (elementsOf elements)
  | .boolean value => .literal (.boolean value)
  | .natural value => .literal (.number value)
  | .integer _ value =>
    if value < 0 then .unary .negate (.literal (.number value.natAbs))
    else .literal (.number value.toNat)
  | .float value => floatOf value
  | .typedArray former elements =>
    let constructor := if former == .byteArray then "Uint8Array" else "Float64Array"
    .call (.member (.symbol (.global constructor)) "from") [.array (elementsOf elements)]
  | .character value => .literal (.string (String.singleton value))
  | .string value => .literal (.string value)
where
  /-- Gives a property of the object of a structure for every field. -/
  initializersOf : List (String × Core.Value) → List TypeScript.Property
    | [] => []
    | (name, value) :: rest =>
      .mk none name (initializerOf value constructorOf) :: initializersOf rest
  /-- Gives the expression of every element of a list, in order. -/
  elementsOf : List Core.Value → List TypeScript.Expression
    | [] => []
    | value :: rest => initializerOf value constructorOf :: elementsOf rest

/-- The parameters that a morphism reads. -/
def morphismNames : Core.Morphism Core.TypeTerm → List String
  | .parameter name => [name]
  | .identity _ => []
  | .compose first second => morphismNames first ++ morphismNames second
  | .map _ _ morphism => morphismNames morphism

/-- Gives the expression of TypeScript that a morphism of a law takes: a variable by its name, an
identity as {lit}`Function.identity`, a composite as a function, and the action of the
functor on a morphism as {lit}`instance.map`, each with its types. -/
def morphismOf (context : Context) : Core.Morphism Core.TypeTerm → TypeScript.Expression
  | .parameter name => .identifier name
  | .identity type =>
    .instantiation (.symbol (.effect "Function" "identity")) [lowerType context type]
  | .compose first second =>
    let name := Core.freshIn (morphismNames first ++ morphismNames second) "input"
    .arrow [] [.mk (.identifier name) none] .inline none
      (.expression (.call (morphismOf context second)
        [.call (morphismOf context first) [.identifier name]]))
  | .map domain codomain morphism =>
    .call (.instantiation (.member (.identifier "instance") "map")
        [lowerType context domain, lowerType context codomain])
      [morphismOf context morphism]

/-- Applies a composite directly to the input of a law. -/
def applyMorphism (context : Context) (morphism : Core.Morphism Core.TypeTerm)
    (value : TypeScript.Expression) : TypeScript.Expression :=
  match morphism with
  | .compose first second => applyMorphism context second (applyMorphism context first value)
  | other => .call (morphismOf context other) [value]

/-- Gives the predicate of TypeScript that a law takes, a function of the variables of the law and
of a value of the domain of its morphisms that tells by {lit}`equivalence` whether the two morphisms
give one value. -/
def lawOf (context : Context) (law : Core.Law Core.TypeTerm) : TypeScript.Property :=
  let equivalence : TypeScript.Expression := match law.equivalence with
    | some object => .instantiation (.identifier "equivalence") [lowerType context object]
    | none => .identifier "equivalence"
  .mk (some (documentationOf law.documentation)) law.name
    (.arrow (law.typeParameters.map fun parameter ↦ .mk .inferred parameter none none)
      ((law.parameters.map fun (name, type) ↦
          .mk (.identifier name) (some (lowerType context type))) ++
        [.mk (.identifier "value") (some (lowerType context law.domain))])
      .inline (some (.keyword .boolean))
      (.expression (.call equivalence
        [applyMorphism context law.left (.identifier "value"),
          applyMorphism context law.right (.identifier "value")])))

end Translator.Effect
