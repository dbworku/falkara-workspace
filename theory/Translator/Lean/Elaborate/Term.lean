/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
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

/-- Tells whether a term of the core names a variable by a name anywhere, bound inside the term or
not, and tells so where the fuel runs out, so that a name it denies is free of the term. -/
def Core.Term.mentions : Nat → String → Core.Term → Bool
  | 0, _, _ => true
  | fuel + 1, name, term =>
    match term with
    | .bound bound | .sample bound => bound == name
    | .natural _ | .number _ | .character _ | .text _ | .unit => false
    | .array elements => elements.any (Core.Term.mentions fuel name)
    | .element inner _ | .field inner _ | .morphism inner | .functorMap _ inner =>
      Core.Term.mentions fuel name inner
    | .pair _ first second | .apply first second | .applyMorphism first second =>
      Core.Term.mentions fuel name first || Core.Term.mentions fuel name second
    | .lambda _ body _ | .positional _ _ _ body _ => Core.Term.mentions fuel name body
    | .bind bound value body =>
      bound == name || Core.Term.mentions fuel name value || Core.Term.mentions fuel name body
    | .construct _ _ fields => fields.any fun (_, value) ↦ Core.Term.mentions fuel name value
    | .global _ arguments | .primitive _ arguments =>
      arguments.any (Core.Term.mentions fuel name)
    | .call function arguments =>
      Core.Term.mentions fuel name function || arguments.any (Core.Term.mentions fuel name)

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
    | .bound _ | .sample _ | .natural _ | .number _ | .character _ | .text _ | .unit => pure term
    | .array elements => return .array (← elements.mapM erase)
    | .element inner index => return .element (← erase inner) index
    | .field inner field => return .field (← erase inner) field
    | .pair fields first second => return .pair fields (← erase first) (← erase second)
    | .apply function argument => return .apply (← erase function) (← erase argument)
    | .call function arguments => return .call (← erase function) (← arguments.mapM erase)
    | .morphism function => return .morphism (← erase function)
    | .functorMap functor morphism => return .functorMap functor (← erase morphism)
    | .applyMorphism morphism argument =>
      return .applyMorphism (← erase morphism) (← erase argument)
    | .lambda binder body result => return .lambda binder (← erase body) result
    | .positional first second rest body result =>
      return .positional first second rest (← erase body) result
    | .bind bound value body => return .bind bound (← erase value) (← erase body)
    | .construct reference carrier fields =>
      return .construct reference carrier (← fields.mapM fun (field, value) ↦ do
        return (field, ← erase value))
    | .global reference arguments => return .global reference (← arguments.mapM erase)
    | .primitive .monadPure [value] => erase value
    | .primitive .monadMap [function, value] | .primitive .monadBind [value, function] => do
      let value ← erase value
      match ← erase function with
      | .lambda { pattern := .name bound, .. } body _ => return .bind bound value body
      | function => return .apply function value
    | .primitive .monadMap₂ [function, first, second] => do
      let first ← erase first
      let second ← erase second
      -- The second value is bound after the first, so the two bind their names only where the
      -- second value names no variable of the name of the first.
      match ← erase function with
      | function@(.lambda { pattern := .name firstBound, .. }
          (.lambda { pattern := .name secondBound, .. } body _) _) =>
        if Core.Term.mentions fuel firstBound second then
          return .apply (.apply function first) second
        else return .bind firstBound first (.bind secondBound second body)
      | function => return .apply (.apply function first) second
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

/-- Gives the binder, inner body, and return type of a lambda tree, allowing an unused unit
binder only where {lit}`allowUnit` holds. -/
private def peelBinder (context : Elaborate.TermContext) (allowUnit : Bool) (name : Lean.Name)
    (domain : Lean.Expr) (used : Bool) (body : TermTree) (codomain : Option Lean.Expr)
    (source : Lean.Expr) : Except Refusal (Core.Binder × TermTree × Option Core.TypeTerm) :=
  let result := codomain.bind (context.types.lookup ·)
  match body with
  | .destructure (.bound pair _) fields first second inner _ =>
    if pair != name.toString then throw (.unboundPattern body.source)
    else if first.hasMacroScopes || second.hasMacroScopes then throw (.unnamedBinder source)
    else
      let names := fields.bind fun names ↦ do
        return (← names.lookup `fst, ← names.lookup `snd)
      pure (⟨.pair names (.name first.toString) (.name second.toString),
        context.types.lookup domain⟩, inner, result)
  | body =>
    let isUnit := match domain with
      | .const unit _ => Translation.formerOf? context.rules unit == some .unit
      | _ => false
    if allowUnit && isUnit && !used then pure (⟨.unit, none⟩, body, result)
    else if name.hasMacroScopes then throw (.unnamedBinder source)
    else pure (⟨.name name.toString, context.types.lookup domain⟩, body, result)

/-- Peels up to {lit}`remaining` consecutive lambda binders from a term tree, returning the peeled
binders in order, the remaining inner body, and the return type of the innermost peeled binder. -/
private def peelBinders (context : Elaborate.TermContext) :
    Nat → TermTree → Option Core.TypeTerm →
    Except Refusal (List Core.Binder × TermTree × Option Core.TypeTerm)
  | 0, body, result => pure ([], body, result)
  | remaining + 1, .lambda name domain used body codomain _ source, _ => do
    let (binder, inner, innerResult) ← peelBinder context false name domain used body codomain
      source
    let (rest, finalBody, finalResult) ← peelBinders context remaining inner innerResult
    return (binder :: rest, finalBody, finalResult)
  | _ + 1, body, result => pure ([], body, result)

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
      | [argument] => return .apply (← translate function) (← translate argument)
      | arguments => return .call (← translate function) (← arguments.mapM translate)
    | .lambda name domain used body codomain arity source => do
      if arity > 1 then
        let (first, inner, firstResult) ←
          peelBinder context false name domain used body codomain source
        match ← peelBinders context (arity - 1) inner firstResult with
        | (second :: rest, finalBody, finalResult) =>
          return .positional first second rest (← translate finalBody) finalResult
        | ([], finalBody, finalResult) =>
          return .lambda first (← translate finalBody) finalResult
      else
        let (binder, inner, result) ←
          peelBinder context true name domain used body codomain source
        return .lambda binder (← translate inner) result
    | .bind name value body source =>
      if name.hasMacroScopes then throw (.unnamedBinder source)
      else return .bind name.toString (← translate value) (← translate body)
    | .destructure _ _ _ _ _ source => throw (.unboundPattern source)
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
          let names := fields.bind fun names ↦ do
            return (← names.lookup `fst, ← names.lookup `snd)
          return .pair names (← translate first) (← translate second)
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
            match fields.bind fun names ↦ do return (← names.lookup `fst, ← names.lookup `snd) with
            | none => return .primitive primitive [step, seed]
            | some (first, second) =>
              -- A step that gives a record gives the pair of its fields, under names that the
              -- step and the seed leave free, so that the step reads the variables it reads and
              -- no name hides one of the seed.
              let fresh := fun (candidates : List String) ↦
                candidates.find? fun name ↦
                  !Core.Term.mentions fuel name step && !Core.Term.mentions fuel name seed
              let some current := fresh ["state", "current", "seed"]
                | throw (.noTestExpression source)
              let some result := fresh ["step", "result", "pair"]
                | throw (.noTestExpression source)
              let pair := Core.Term.pair none (.field (.bound result) first)
                (.field (.bound result) second)
              let paired := match primitive with
                | .sequenceUnfold => Core.Term.lambda ⟨.name current, none⟩
                    (.primitive .optionMap
                      [.lambda ⟨.name result, none⟩ pair, .apply step (.bound current)])
                | _ => .lambda ⟨.name current, none⟩
                    (.bind result (.apply step (.bound current)) pair)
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
                  pure (.lambda ⟨.name "value", none⟩ (component (.bound "value") `fst 0))
                else if Translation.isStructural context.rules .second projection then
                  pure (.lambda ⟨.name "value", none⟩ (component (.bound "value") `snd 1))
                else translate function
              | function => translate function
            return .primitive primitive [mapped, ← translate stream]
          | primitive, explicit => return .primitive primitive (← explicit.mapM translate)
        | _, _ => throw (.noTestExpression source)
      | none =>
        match head with
        | .projection field parameters =>
          match arguments[parameters]?, arguments.drop (parameters + 1) with
          | some (.mk value _), [] => return .field (← translate value) field
          -- A field whose type is a function takes its arguments after the structure.
          | some (.mk value _), rest =>
            return .call (.field (← translate value) field)
              (← rest.mapM fun | .mk argument _ => translate argument)
          | none, _ => throw (.noTestExpression source)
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
