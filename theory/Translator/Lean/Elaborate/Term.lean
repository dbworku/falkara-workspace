/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translation.Rule
public import Translator.Lean.Tree.Term

/-!
# Term

The module defines the translation of the tree of a term of a theorem or a definition into a term
of the core, by the rules of the translator where one holds at the constant of an application, and
by what the environment tells of the constant otherwise: a pair as a pair, a record where the type
of the pair names its fields, a component of a pair as the field of the record or the element of
the tuple, a morphism applied to an argument as the application of the morphism, the first element
of a stream that the test draws as the first element of the data, a character, a natural number,
and a list literal as the literal, an erasure as the argument it keeps, and a primitive as its
application to the explicit arguments of the constant; a string literal as the string; a field of a
structure that the theory labels as the field, the constructor of a structure of the theory as the
construction from its fields, the constructor of a bundled structure as the construction of the
kind of system it builds from the fields whose values are no types, and a function of the theory as
its call on its explicit arguments. An application of a local function is the application to one
argument after another, a function of one parameter a function by the pattern of its binder, and a
value bound to a name a binding. Every other tree refuses with the reason.

## Implementation Notes

A function that takes its parameter apart at once binds the pattern of a pair in place of the
parameter, so the name that Lean makes up for the parameter never reaches the core, and a function
whose parameter is the one value of the unit type and unused binds no name. A pair taken apart
anywhere else refuses, as no function opens there.

The carrier of a bundled structure that a local binds is left for a target to infer from the
fields, and every other carrier refuses, as its type is read with the type parameters of the
declaration whose body it builds. A design is the exception, as its terms are closed: it gives the
type of the core of every closed carrier and of every parameter of its functions, which a target
cannot infer where a function is the field of a structure, so such a carrier and such a parameter
take their types.

The zip of two streams takes the pair constructor as its function alone, and a target zips into
pairs, so the translation keeps the two streams alone. The map of a stream by a component of a pair
takes a function of one parameter, {lit}`value`, that takes the component apart as the elements of
the stream are, records or tuples.

The unfold of a stream or a sequence takes a step that gives a pair, while the structure of a
coalgebra gives the record of its functor, which Lean takes for the same pair. A step that gives a
record is therefore the function that binds what the step gives and gives the pair of its fields,
within the map of the option for a sequence, under names that the step leaves free.

A primitive that the target does not implement refuses with the reason of the target, which the
translation takes as an argument, so it names no target.

The body of a function in a monad translates once, at the monad that the function takes as a
parameter, and takes the identity monad by a pass of its own, which erases the operations of the
monad, as {name}`pure`, {lit}`<$>`, {lit}`>>=`, and {lit}`Applicative.map₂` of the identity monad
are the value, the application, the binding, and the application to two values, which the round
trip of the translator checks against the definition at the identity monad, so the erasure adds no
trust.

Every translation takes fuel, a step for every node, and refuses where it runs out, so it ends on
every tree.
-/

public section

namespace Translator.Lean

open Falkara

/-- What a translation of a term knows beyond the term: the rules of the translator, the streams
that the test draws, and the reason why the target does not implement a primitive, where it does
not. -/
structure Elaborate.TermContext where
  /-- The rules of the translator. -/
  rules : List Translation.Rule
  /-- The streams that the test draws, by their names. -/
  streams : List String
  /-- The reason why the target does not implement a primitive, where it does not. -/
  unavailable : Core.Primitive → Option String
  /-- The types of the core that the closed types of Lean take where a target cannot infer them,
  the parameters of the functions and the carriers of the structures of a design, and none
  elsewhere. -/
  types : List (Lean.Expr × Core.TypeTerm) := []

/-- Gives the term of the core that the body of a function in a monad takes at the identity monad,
the term whose operations of the monad the identity erases: a value that a function of one name
maps or binds as the binding of the name to the value, two values that a function of two names maps
as the bindings of the names to the values, any other map or bind as the application of the
function to the values, and a pure value as the value, or refuses where the fuel runs out. -/
def Core.Term.atIdentity (name : Lean.Name) : Nat → Core.Term → Except Refusal Core.Term
  | 0, _ => throw (.identityFuel name)
  | fuel + 1, term =>
    let erase := Core.Term.atIdentity name fuel
    match term with
    | .bound _ | .sample _ | .natural _ | .number _ | .character _ | .text _ | .unit
      | .numeral .. => pure term
    | .array elements => return .array (← elements.mapM erase)
    | .element inner index => return .element (← erase inner) index
    | .field inner field => return .field (← erase inner) field
    | .pair fields first second => return .pair fields (← erase first) (← erase second)
    | .call function arguments => return .call (← erase function) (← arguments.mapM erase)
    | .morphism function => return .morphism (← erase function)
    | .functorMap functor morphism => return .functorMap functor (← erase morphism)
    | .applyMorphism morphism argument =>
      return .applyMorphism (← erase morphism) (← erase argument)
    | .lambda binders body result => return .lambda binders (← erase body) result
    | .bind bound value body => return .bind bound (← erase value) (← erase body)
    | .construct reference carrier fields =>
      return .construct reference carrier (← fields.mapM fun (field, value) ↦ do
        return (field, ← erase value))
    | .global reference arguments => return .global reference (← arguments.mapM erase)
    | .primitive .monadPure [value] => erase value
    | .primitive .monadMap [function, value] | .primitive .monadBind [value, function] => do
      let value ← erase value
      match ← erase function with
      | function@(.lambda [{ pattern := .name bound, .. }] body _) =>
        if value.mentions bound then return .call function [value]
        else return .bind bound value body
      | .lambda [{ pattern := .unit, .. }] body _ => return body
      | .global ref [] => return .global ref [value]
      | function => return .call function [value]
    | .primitive .monadMap₂ [function, first, second] => do
      let first ← erase first
      let second ← erase second
      -- The bindings stand in one block, so the two bind their names only where they differ and
      -- neither value mentions a name bound in the block before or at it.
      match ← erase function with
      | function@(.lambda [{ pattern := .name firstBound, .. },
          { pattern := .name secondBound, .. }] body _) =>
        if firstBound == secondBound || first.mentions firstBound ||
            second.mentions firstBound || second.mentions secondBound then
          return .call function [first, second]
        else return .bind firstBound first (.bind secondBound second body)
      | .global ref [] => return .global ref [first, second]
      | function => return .call function [first, second]
    | .primitive primitive arguments => return .primitive primitive (← arguments.mapM erase)

/-- Gives the domain of the first argument of an application: the constant that it applies, a
parameter, or none of both. -/
def TermTree.domainOf : List TermArgument → Translation.Domain
  | .mk (.apply domain _ _ _ _) _ :: _ => .constant domain
  | .mk (.bound _ _) _ :: _ => .parameter
  | _ => .every

/-- Gives the trees of the explicit arguments of an application. -/
def TermTree.explicitOf (arguments : List TermArgument) : List TermTree :=
  arguments.filterMap fun
    | .mk tree true => some tree
    | .mk _ false => none

/-- Gives the pair of field names for {lit}`fst` and {lit}`snd`, where a record names both. -/
private def pairFieldsOf (fields : Option (List (Lean.Name × String))) : Option (String × String) :=
  fields.bind fun names ↦ do return (← names.lookup `fst, ← names.lookup `snd)

/-- Gives the pattern of the core that a pattern of a pair takes, or refuses with the reason where
it binds a component to no name. -/
private def patternOf (source : Lean.Expr) : PairPattern → Except Refusal Core.Pattern
  | .name name =>
    if name.hasMacroScopes then throw (.unnamedBinder source) else pure (.name name.toString)
  | .pair fields first second =>
    return .pair (pairFieldsOf fields) (← patternOf source first) (← patternOf source second)

/-- Gives every name that a pattern of a pair binds, in order, with the component of a term that the
pattern binds it to: the field of a record where the type of a pair names its fields, and the
element of a tuple otherwise. -/
private def componentsOf (whole : Core.Term) : PairPattern → List (Lean.Name × Core.Term)
  | .name name => [(name, whole)]
  | .pair fields first second =>
    let component := fun (field : Lean.Name) (index : Nat) ↦
      match fields.bind (·.lookup field) with
      | some name => Core.Term.field whole name
      | none => .element whole index
    componentsOf (component `fst 0) first ++ componentsOf (component `snd 1) second

/-- Gives the core binder for a single binder of a function tree. -/
private def binderOf (context : Elaborate.TermContext) (alone : Bool) (source : Lean.Expr)
    (binder : TermBinder) : Except Refusal Core.Binder := do
  if let some pattern := binder.pair then
    return ⟨← patternOf source pattern, context.types.lookup binder.domain⟩
  let isUnit := match binder.domain with
    | .const unit _ => Translation.formerOf? context.rules unit == some .unit
    | _ => false
  if alone && isUnit && !binder.used then return ⟨.unit, none⟩
  if binder.name.hasMacroScopes then throw (.unnamedBinder source)
  return ⟨.name binder.name.toString, context.types.lookup binder.domain⟩

/-- Gives the term of the core that the tree of a term takes, or refuses with the reason. -/
def TermTree.toTerm (context : Elaborate.TermContext) : Nat → TermTree → Except Refusal Core.Term
  | 0, tree => throw (.fuel tree.source)
  | fuel + 1, tree =>
    let translate := TermTree.toTerm context fuel
    match tree with
    | .bound name _ => pure (.bound name)
    | .text value _ => pure (.text value)
    | .literal _ source | .other source => throw (.noTestExpression source)
    | .call function arguments _ => do
      match arguments with
      | [] => translate function
      | arguments => return .call (← translate function) (← arguments.mapM translate)
    | .lambda binders body codomain source => do
      let result := codomain.bind (context.types.lookup ·)
      match binders, body with
      | [single], .destructure (.bound pair _) pattern inner _ =>
        if pair != single.name.toString then throw (.unboundPattern body.source)
        let binder ← binderOf context true source { single with pair := some pattern }
        return .lambda [binder] (← translate inner) result
      | binders, body =>
        let alone := binders.length == 1
        return .lambda (← binders.mapM (binderOf context alone source)) (← translate body) result
    | .bind name value body source =>
      if name.hasMacroScopes then throw (.unnamedBinder source)
      else return .bind name.toString (← translate value) (← translate body)
    | .destructure (.bound pair _) pattern inner source => do
      -- A local taken apart binds every component that the body names to its projection of the
      -- local, in the order of the pattern.
      let inner ← translate inner
      let components := componentsOf (.bound pair) pattern
      if components.any (·.1.toString == pair) then throw (.unboundPattern source)
      components.foldrM (init := inner) fun (name, component) body ↦ do
        if !inner.mentions name.toString then return body
        if name.hasMacroScopes then throw (.unnamedBinder source)
        return .bind name.toString component body
    | .destructure _ _ _ source => throw (.unboundPattern source)
    | .apply constant head arguments fields source =>
      -- A component of a pair is the field of its record where the type of the pair names it, and
      -- the element of its tuple otherwise.
      let component := fun (pair : Core.Term) (field : Lean.Name) (index : Nat) ↦
        match fields.bind (·.lookup field) with
        | some name => Core.Term.field pair name
        | none => .element pair index
      let explicit := TermTree.explicitOf arguments
      match Translation.ruleOf? context.rules constant arguments.length
          (TermTree.domainOf arguments) with
      | some rule =>
        match rule.action, explicit with
        | .structural .pair, [first, second] => do
          return .pair (pairFieldsOf fields) (← translate first) (← translate second)
        | .structural .first, [pair] => return component (← translate pair) `fst 0
        | .structural .second, [pair] => return component (← translate pair) `snd 1
        | .structural .coercion, [function, argument] =>
          -- A morphism applies as the function that its erasure keeps.
          match function with
          | .apply erased _ erasedArguments _ _ =>
            match Translation.ruleOf? context.rules erased erasedArguments.length
                (TermTree.domainOf erasedArguments) with
            | some { action := .erase kept, .. } =>
              match erasedArguments[kept]? with
              | some (.mk morphism _) =>
                return .applyMorphism (← translate morphism) (← translate argument)
              | none => throw (.noTestExpression source)
            | _ => throw (.noTestExpression source)
          | _ => throw (.noTestExpression source)
        | .structural .head, [stream] =>
          -- The first element of a stream that the test draws is the first element of its
          -- prefix.
          match stream with
          | .bound name _ =>
            if context.streams.contains name then pure (.element (.sample name) 0)
            else throw (.undrawnHead source)
          | _ => throw (.undrawnHead source)
        | .erase kept, _ =>
          match arguments[kept]? with
          | some (.mk kept _) => translate kept
          | none => throw (.noTestExpression source)
        | .structural .morphism, [function] => return .morphism (← translate function)
        | .structural .characterLiteral, [.literal value _] => pure (.character (Char.ofNat value))
        | .structural .naturalLiteral, [.literal value _] => pure (.number value)
        -- A numeral of another type of numbers takes the former of its type, its first argument,
        -- and a scientific literal the sign of its exponent, which is negative where it is true.
        | .structural .numeral, explicit =>
          let numeral := fun (mantissa : Nat) (exponent : Int) ↦
            match TermTree.domainOf arguments with
            | .constant domain => match Translation.formerOf? context.rules domain with
              | some former => pure (Core.Term.numeral former mantissa exponent)
              | none => throw (.noTestExpression source)
            | _ => throw (.noTestExpression source)
          match explicit with
          | [.literal value _] => numeral value 0
          | [.literal mantissa _, .apply sign _ [] _ _, .literal exponent _] =>
            numeral mantissa (if (Translation.constantsOf context.rules (.primitive .booleanTrue)
              ).contains sign then -exponent else exponent)
          | _ => throw (.noTestExpression source)
        | .structural .arrayNil, [] => pure (.array [])
        | .structural .unitValue, [] => pure .unit
        | .structural .arrayCons, [head, tail] => do
          let head ← translate head
          match ← translate tail with
          | .array elements => return .array (head :: elements)
          | _ => throw (.noTestExpression source)
        -- The action of a functor that is a type parameter on a morphism is the action of the
        -- instance that a target takes of the functor.
        | .structural .functorMap, [.bound functor _, morphism] =>
          return .functorMap functor (← translate morphism)
        | .primitive primitive, explicit => do
          if let some reason := context.unavailable primitive then
            throw (.unavailablePrimitive source reason)
          match primitive, explicit with
          | .rationalLiteral, [.literal value _] => pure (.primitive primitive [.natural value])
          | .rationalLiteral, _ => throw (.noTestExpression source)
          | .streamZip, [function, first, second] =>
            let paired := match function with
              | .apply pair _ [_, _] _ _ => Translation.isStructural context.rules .pair pair
              | _ => false
            unless paired do throw (.zipWithoutPairs source function.source)
            return .primitive primitive [← translate first, ← translate second]
          | .streamUnfold, [step, seed] | .sequenceUnfold, [step, seed] => do
            let step ← translate step
            let seed ← translate seed
            match pairFieldsOf fields with
            | none => return .primitive primitive [step, seed]
            | some (first, second) =>
              -- A step that gives a record gives the pair of its fields, under names that the
              -- step and the seed leave free, so that the step reads the variables it reads and
              -- no name hides one of the seed.
              let fresh := fun (candidates : List String) ↦
                candidates.find? fun name ↦ !step.mentions name && !seed.mentions name
              let some current := fresh ["state", "current", "seed"]
                | throw (.noTestExpression source)
              let some result := fresh ["step", "result", "pair"]
                | throw (.noTestExpression source)
              let pair := Core.Term.pair none (.field (.bound result) first)
                (.field (.bound result) second)
              let paired := match primitive with
                | .sequenceUnfold => Core.Term.lambda [⟨.name current, none⟩]
                    (.primitive .optionMap
                      [.lambda [⟨.name result, none⟩] pair, .call step [.bound current]])
                | _ => .lambda [⟨.name current, none⟩]
                    (.bind result (.call step [.bound current]) pair)
              return .primitive primitive [paired, seed]
          | .streamMapAccum, _ =>
            -- A step that gives a record refuses, as the template takes a pair apart, and no step
            -- of the theory gives one.
            if fields.isSome then throw (.recordStep source)
            else return .primitive primitive (← explicit.mapM translate)
          | .streamMap, [function, stream] | .sequenceMap, [function, stream] =>
            -- A component of a pair as the function takes apart the elements of the stream.
            let mapped ← match function with
              | .apply projection _ [_, _] _ _ =>
                if Translation.isStructural context.rules .first projection then
                  pure (.lambda [⟨.name "value", none⟩] (component (.bound "value") `fst 0))
                else if Translation.isStructural context.rules .second projection then
                  pure (.lambda [⟨.name "value", none⟩] (component (.bound "value") `snd 1))
                else translate function
              | function => translate function
            return .primitive primitive [mapped, ← translate stream]
          | primitive, explicit => return .primitive primitive (← explicit.mapM translate)
        | _, _ => throw (.noTestExpression source)
      | none =>
        match head with
        | .projection field parameters =>
          match arguments[parameters]? with
          | some (.mk value _) => return .field (← translate value) field
          | none => throw (.noTestExpression source)
        | .constructor reference names parameters => do
          let values ← (arguments.drop parameters).mapM fun | .mk value _ => translate value
          return .construct reference none (names.zip values)
        | .bundle reference names parameters => do
          let fields := names.zip ((arguments.drop parameters).map fun | .mk value _ => value)
          -- The carrier of a structure that a local binds is the field of the local, and a closed
          -- carrier of a design takes its type.
          let carrier ← match (fields.filter (·.1.2)).map Prod.snd with
            | [TermTree.apply _ (.projection _ carrierParameters) carrierArguments _ _] =>
              match carrierArguments.drop carrierParameters with
              | [.mk (.bound _ _) _] => pure none
              | _ => throw (.unreadCarrier source)
            | [carrier] => match context.types.lookup carrier.source with
              | some type => pure (some type)
              | none => throw (.unreadCarrier source)
            | _ => throw (.unreadCarrier source)
          return .construct reference carrier (← (fields.filter (!·.1.2)).mapM
            fun ((name, _), value) ↦ return (name, ← translate value))
        -- A function without parameters is called with no arguments, while a value is the
        -- constant itself.
        | .function reference true => return .call (.global reference []) []
        | .function reference false => return .global reference (← explicit.mapM translate)
        | .plain => throw (.noTestExpression source)

end Translator.Lean
