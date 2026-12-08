/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translation.Rule

/-!
# Print

The module defines the text of Lean that a type and a value of the core take, the target of the
round trip of the translator, which prints the core back into Lean so that a check closes it
against the declaration of the theory it was read from by {tactic}`rfl`: a type by the constants
that the rules of the translator give its formers, a type parameter and the object of a type lambda
by their names, the object of a functor that is a parameter by the object of a functor, the object
of a type constructor that is a parameter by its application, a function type by its parameters,
and a morphism of the category of types by the constant of its rule, {lit}`TypeCat.Hom`; a value
by its rational numbers, its pairs, and the anonymous constructors of its structures; and a term,
the body of a function, by the forms of Lean that the reading reads.

## Implementation Notes

The text names every constant by the rule that gives its former or its structural part, so the
round trip names no constant of Lean beyond the rules, as the reading does.

A declaration of the theory takes its arguments in the order that a target takes them, which leaves
out every instance and moves every argument with a default value last, so a type that applies one
has no text, and the round trip lists it with the reason rather than printing it.

A product takes the text of the pair of its two fields, as the object of a functor whose
declaration names the fields is the pair that the functor gives, which the check reduces.

A term names its fields by the names that a target gives them, so the printing takes the projection
of Lean of every field from its context. A morphism that a function gives takes the constant of its
rule, {lit}`TypeCat.ofHom`, wherever the theory makes one, as the core keeps it apart from the
function. A bundled structure takes its carrier where the core gives it, as a product of carriers,
which Lean infers from no pattern, and {lit}`_` otherwise, and a structure of data takes its fields
alone.

A morphism applies by {lit}`ConcreteCategory.hom`, whose argument Lean unifies with a morphism by
unfolding its type, so a morphism that a {lit}`let` binds applies, whose type Lean reads as the
object of a functor, where an application by coercion would find no function.

An operation of the monad that the body of a function takes as a type parameter takes the type of
a computation of the monad, {lit}`(pure x : m _)`, as Lean infers the monad of {name}`pure` from no
argument, and the map of a sum takes the type of a sum, {lit}`(f <$> x : Sum _ _)`, as Lean infers
no sum from the step of a coalgebra, whose type is the object of a functor.
-/

public section

namespace Translator.LeanTarget

/-- What a printing of a type knows beyond the type: the rules of the translator, the type
parameters that are functors, whose objects take the object of a functor, and the name of the local
that stands for the object of a type lambda. -/
structure Context where
  /-- The rules of the translator. -/
  rules : List Falkara.Translation.Rule
  /-- The type parameters that are functors. -/
  functors : List String
  /-- The name of the local that stands for the object of a type lambda. -/
  target : String
  /-- The text of Lean of every type parameter that stands for a field of a parameter, such as
  {lit}`first.V` for {lit}`FirstState`. -/
  parameters : List (String × String) := []

/-- Gives the text of the constant that the rules give an action, or the reason where they give
none. -/
def constantOf (context : Context) (action : Falkara.Translation.Action) : Except String String :=
  match (Falkara.Translation.constantsOf context.rules action).head? with
  | some constant => pure constant.toString
  | none => throw s!"the rules give no constant the action {repr action}"

mutual

/-- Gives the text of Lean that a type of the core takes, or the reason where it has none. -/
def TypeTerm.toLean (context : Context) : Core.TypeTerm → Except String String
  | .rational => constantOf context (.type .rational)
  | .string => constantOf context (.type .string)
  | .boolean => constantOf context (.type .boolean)
  | .unit => constantOf context (.type .unit)
  | .character => constantOf context (.type .character)
  | .natural => constantOf context (.type .natural)
  | .numeric former => constantOf context (.type former)
  | .parameter name => pure ((context.parameters.lookup name).getD name)
  | .target => pure context.target
  | .option element => do
    return s!"({← constantOf context (.type .option)} {← TypeTerm.toLean context element})"
  | .array element => do
    return s!"({← constantOf context (.type .array)} {← TypeTerm.toLean context element})"
  | .stream element => do
    return s!"({← constantOf context (.type .stream)} {← TypeTerm.toLean context element})"
  | .sequence element => do
    return s!"({← constantOf context (.type .sequence)} {← TypeTerm.toLean context element})"
  | .product _ [.mk _ first, .mk _ second] => do
    return s!"({← constantOf context (.type .product)} {← TypeTerm.toLean context first} \
      {← TypeTerm.toLean context second})"
  | .product .. => throw "a product of other than two fields has no pair of Lean"
  | .sum left right => do
    return s!"({← constantOf context (.type .sum)} {← TypeTerm.toLean context left} \
      {← TypeTerm.toLean context right})"
  | .computation success failure requirements => do
    return s!"({← constantOf context (.type .reader)} {← TypeTerm.toLean context requirements} \
      ({← constantOf context (.type .except)} {← TypeTerm.toLean context failure}) \
      {← TypeTerm.toLean context success})"
  | .computationStream element failure requirements => do
    return s!"({← constantOf context (.type .monadicStream)} \
      ({← constantOf context (.type .reader)} {← TypeTerm.toLean context requirements} \
      ({← constantOf context (.type .except)} {← TypeTerm.toLean context failure})) \
      {← TypeTerm.toLean context element})"
  | .resumption element result => do
    return s!"({← constantOf context (.type .resumption)} {← TypeTerm.toLean context element} \
      {← TypeTerm.toLean context result})"
  | .computationResumption element result failure requirements => do
    return s!"({← constantOf context (.type .monadicResumption)} \
      ({← constantOf context (.type .reader)} {← TypeTerm.toLean context requirements} \
      ({← constantOf context (.type .except)} {← TypeTerm.toLean context failure})) \
      {← TypeTerm.toLean context element} {← TypeTerm.toLean context result})"
  | .apply constructor argument => do
    let argument ← TypeTerm.toLean context argument
    match constructor with
    | .parameter name =>
      if context.functors.contains name then
        return s!"({← constantOf context (.structural .functorObject)} {name} {argument})"
      else return s!"({name} {argument})"
    | .option => return s!"({← constantOf context (.type .option)} {argument})"
    | .identity _ => return s!"({← constantOf context (.type .identity)} {argument})"
    | .named .. => throw "a declaration of the theory takes its arguments in the order of a target"
  | .named .. => throw "a declaration of the theory takes its arguments in the order of a target"
  | .function typeParameters parameters result => do
    let generics := String.join (typeParameters.map fun name ↦ s!"\{{name} : Type} → ")
    return s!"({generics}{← NamedType.parametersToLean context parameters}\
      {← TypeTerm.toLean context result})"
  | .morphism (.mk _ domain) codomain => do
    return s!"({← constantOf context (.structural .typeHom)} {← TypeTerm.toLean context domain} \
      {← TypeTerm.toLean context codomain})"

/-- Gives the text of the parameters of a function type, each a binder followed by an arrow. -/
def NamedType.parametersToLean (context : Context) :
    List Core.NamedType → Except String String
  | [] => pure ""
  | .mk name type :: rest => do
    return s!"({name} : {← TypeTerm.toLean context type}) → \
      {← NamedType.parametersToLean context rest}"

end

/-- What a printing of a term knows beyond what a printing of a type knows: the projection of Lean
that every field of the core takes, such as {lit}`str` for {lit}`structure` and {lit}`1` for
{lit}`output`. -/
structure TermContext extends Context where
  /-- The projection of Lean of every field of the core, by the name of the field. -/
  fields : List (String × String)
  /-- The name of the monad that the body of a function takes as a type parameter, where it takes
  one. -/
  monad : Option String := none
  /-- The bundled structures of the theory, whose construction takes a carrier. -/
  bundles : List Core.Reference := []

/-- Gives the text of Lean that a pattern of the core takes. -/
def Pattern.toLean : Core.Pattern → String
  | .name name => name
  | .pair _ first second => s!"({Pattern.toLean first}, {Pattern.toLean second})"
  | .unit => "_"

/-- Gives the text of Lean that the binder of a function takes, with the type of its parameter
where the core gives one. -/
def Binder.toLean (context : Context) (binder : Core.Binder) : Except String String :=
  match binder.type with
  | some type => return s!"({Pattern.toLean binder.pattern} : {← TypeTerm.toLean context type})"
  | none => pure (Pattern.toLean binder.pattern)

/-- Gives the text of Lean that a term of the core takes, or the reason where it has none: a
variable by its name, a natural number as a literal, typed where it is of the natural numbers, a
character, a string, and a list as their literals, an element of a pair and a field by their
projections, a pair, an application, the application of a morphism by the function of the morphism
and the morphism of a function by its constructor, each as the rules give them, a function by its
binder, a binding as a {lit}`let`, a structure by its anonymous constructor with its carrier,
{lit}`_` where the core leaves it to a target, a function of the theory by its declaration, and a
primitive by the constant that the rules give it, each on its explicit arguments, save the default
that an element of an array by its index takes from the type of the elements. -/
def Term.toLean (context : TermContext) : Nat → Core.Term → Except String String
  | 0, _ => throw "printing the term takes more steps than its depth"
  | fuel + 1, term =>
    let print := Term.toLean context fuel
    match term with
    | .bound name => pure name
    | .sample name => throw s!"the data `{name}` of a test have no term of Lean"
    | .natural value => pure (toString value)
    | .number value => return s!"({value} : {← constantOf context.toContext (.type .natural)})"
    | .numeral former mantissa exponent =>
      return s!"({mantissa}{if exponent == 0 then "" else s!"e{exponent}"} : \
        {← constantOf context.toContext (.type former)})"
    | .character value => pure value.quote
    | .text value => pure value.quote
    | .unit => constantOf context.toContext (.structural .unitValue)
    | .array elements => do
      return s!"[{", ".intercalate (← elements.mapM print)}]"
    | .element pair index => return s!"({← print pair}).{index + 1}"
    | .field value name => do
      let some projection := context.fields.lookup name
        | throw s!"the field `{name}` has no projection of Lean"
      return s!"({← print value}).{projection}"
    | .pair _ first second => return s!"({← print first}, {← print second})"
    | .call function arguments => do
      return s!"({← print function}{String.join (← arguments.mapM fun argument ↦ do
        return s!" {← print argument}")})"
    | .applyMorphism morphism argument => do
      return s!"({← constantOf context.toContext (.erase 8)} {← print morphism} \
        {← print argument})"
    | .morphism function => do
      return s!"({← constantOf context.toContext (.structural .morphism)} {← print function})"
    | .functorMap functor morphism => do
      return s!"({← constantOf context.toContext (.structural .functorMap)} {functor} \
        {← print morphism})"
    | .lambda binders body _ => do
      let binders ← binders.mapM (Binder.toLean context.toContext)
      return s!"(fun {" ".intercalate binders} ↦ {← print body})"
    | .bind name value body => return s!"(let {name} := {← print value}; {← print body})"
    | .construct reference carrier fields => do
      let carrier ← match carrier with
        | some type => TypeTerm.toLean context.toContext type
        | none => pure "_"
      let values ← fields.mapM fun (_, value) ↦ print value
      -- A structure of data has no carrier.
      return s!"⟨{", ".intercalate
        (if context.bundles.contains reference then carrier :: values else values)}⟩"
    | .global reference arguments => do
      return s!"({reference.declaration}{String.join (← arguments.mapM fun argument ↦ do
        return s!" {← print argument}")})"
    | .primitive primitive arguments => do
      -- An element of an array by its index takes the default of its elements from their type.
      let arguments := if primitive == .arrayGet then arguments.take 2 else arguments
      let applied := s!"({← constantOf context.toContext (.primitive primitive)}\
        {String.join (← arguments.mapM fun argument ↦ do return s!" {← print argument}")})"
      -- The map of a sum names the sum, which Lean infers from no argument where the argument is
      -- the step of a coalgebra, whose type is the object of a functor. An operation of the monad
      -- that the function takes as a type parameter names the monad, which Lean infers from no
      -- argument of `pure`, and from no other where the argument is a `let` of a step.
      if primitive == .sumMap then
        return s!"({applied} : {← constantOf context.toContext (.type .sum)} _ _)"
      match context.monad with
      | some monad =>
        if context.rules.any fun rule ↦
            rule.action == .primitive primitive && rule.domain == .parameter then
          return s!"({applied} : {monad} _)"
        else return applied
      | none => return applied

/-- Gives the text of Lean that a value of the core takes. -/
def Value.toLean (context : Context) : Core.Value → Except String String
  | .rational numerator denominator => do
    return s!"(({numerator} : {← constantOf context (.type .rational)}) / {denominator})"
  | .pair first second => do
    return s!"({← Value.toLean context first}, {← Value.toLean context second})"
  | .structure _ fields => do
    return s!"⟨{", ".intercalate (← fieldsToLean fields)}⟩"
  | .array elements => do
    return s!"[{", ".intercalate (← elementsToLean elements)}]"
  | .boolean value => pure (toString value)
  | .natural value => return s!"({value} : {← constantOf context (.type .natural)})"
  | .integer former value => return s!"({value} : {← constantOf context (.type former)})"
  | .float32 bits => return s!"({← constantOf context (.type .float32)}.ofBits {bits})"
  | .float value => return s!"({← constantOf context (.type .float)}.ofBits {value.toBits})"
  | .typedArray former elements => do
    return s!"({← constantOf context (.type former)}.mk #[{", ".intercalate
      (← elementsToLean elements)}])"
  | .character value => pure value.quote
  | .string value => pure value.quote
where
  /-- Gives the texts of the values of the fields of a structure, in order. -/
  fieldsToLean : List (String × Core.Value) → Except String (List String)
    | [] => pure []
    | (_, value) :: rest => return (← Value.toLean context value) :: (← fieldsToLean rest)
  /-- Gives the texts of the elements of a list, in order. -/
  elementsToLean : List Core.Value → Except String (List String)
    | [] => pure []
    | value :: rest => return (← Value.toLean context value) :: (← elementsToLean rest)

end Translator.LeanTarget
