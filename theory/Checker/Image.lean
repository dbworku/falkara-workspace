/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Diagnostics
public import Lean.Environment

import Checker.Design.Derived
import Lean.Replay
import LeanExport.Parse

meta import Mathlib.Init -- shake: keep

/-!
# Image

The module defines the image of the checker and the check of a diagram of signals against it. The
image is the export of Lean, the format of {lit}`lean4export` that {lit}`leanexport` writes, of
every constant that a diagram may name and of every constant that they name in turn, their proofs
included, beside the definitions {lit}`Checker.Image.<field>`, each a field of the grammar of the
wiring of machines as its value, {lit}`Checker.Image.Operation.<name>`, each an operation of the
palette as its value, and {lit}`Checker.Image.package`, the namespace of the boxes of the palette.
The load of an image parses the export and replays every constant through the kernel of Lean, as
{lit}`leanchecker --from-export` does, so the checker trusts no constant of the image but the
kernel.

The check of a diagram takes every leaf box as a definition of the image under the namespace of the
boxes, applied to the term of the value of every parameter, every box of an operation as the machine
of the function that applies the value of its definition to the two components of its input, the
constant boxes as the terms of their values, and the input boxes and the delay boxes
as the terms of their values, compiles the diagram by {name}`Translator.Wiring.compile`, has the
kernel of Lean check the machine, its state, its inputs, and its outputs, and reads the first values
of the outputs that the kernel computes, a refusal of the diagram a value of its diagnostics.

## Implementation Notes

The checker holds no elaborator and no environment extension, as the image holds constants alone:
it types a leaf by the kernel, {name}`Lean.Kernel.check`, matches its type against the type of the
machine of a function that the grammar gives, syntactically, and gives its state space by the
reduction of the kernel of the first projection of the structure of the machine. A parameter that
holds a text of Lean refuses, as no elaboration reads it.

The first values reduce by the kernel, {name}`Lean.Kernel.whnf`, a rational number by the
projections of its numerator and its denominator, and a pair by the projections of its components,
every structure by the name that the grammar gives it. Every value is read from natural numbers,
which one term takes one after another by the recursor of the natural numbers, so that the kernel
checks the term and reduces it once, and reduces once the steps of the machine that the values
share.

The identity of an image is the hash of its bytes, {name}`ByteArray.hash`, which the palette of the
editor holds as well, so that the editor offers the check of a checker that holds the image of its
palette alone. The hash finds a stale image and is no signature.

The kernel checks without a limit of heartbeats, {name}`Lean.Kernel.check` taking none, so the size
of a diagram is bounded where the checker takes it, by the size of the request.
-/

public section

namespace Translator

/-- The image of the checker, loaded and checked by the kernel of Lean: the environment of its
constants, the grammar that its definitions give, the namespace of the boxes of the palette, and
its identity. -/
structure Image where
  /-- The environment of the constants of the image, every one checked by the kernel. -/
  environment : Lean.Environment
  /-- The grammar of the wiring of machines that the definitions of the image give. -/
  grammar : Wiring.Grammar
  /-- The namespace of the boxes of the palette. -/
  package : Lean.Name
  /-- The identity of the image, the hash of its bytes in hexadecimal digits. -/
  identity : String

/-- The name of the definition of the image that holds the namespace of the boxes of the palette as
a string. -/
def Image.packageName : Lean.Name := `Checker.Image.package

/-- Gives the identity of an image, the hash of its bytes in sixteen hexadecimal digits. -/
def Image.identityOf (bytes : ByteArray) : String :=
  let digits := Nat.toDigits 16 bytes.hash.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- Gives the message of a refusal of the kernel of Lean, by its kind. -/
def Image.describe : Lean.Kernel.Exception → String
  | .unknownConstant _ name => s!"the constant `{name}` is unknown"
  | .appTypeMismatch .. => "an argument has another type than its function takes"
  | .funExpected .. => "a term that is no function is applied"
  | .typeExpected .. => "a term that is no type stands for a type"
  | .exprTypeMismatch .. | .letTypeMismatch .. | .declTypeMismatch .. =>
    "a term has another type than it is given"
  | .invalidProj .. => "a projection names no field of its structure"
  | .other message => message
  | .deterministicTimeout => "the check runs out of its heartbeats"
  | .excessiveMemory => "the check runs out of memory"
  | .deepRecursion => "the check recurses too deeply"
  | .interrupted => "the check is interrupted"
  | _ => "the term is ill-typed"

/-- Gives the image of the bytes of an export, every constant replayed through the kernel of Lean
with the check of the quotient that {lit}`leanchecker` makes, or refuses with the reason where the
export does not parse, the kernel refuses a constant, or the image holds no grammar. -/
def Image.load (bytes : ByteArray) : IO (Except String Image) := do
  let loaded ← (do
    let buffer ← IO.mkRef ({ data := bytes } : IO.FS.Stream.Buffer)
    let exported ← LeanExport.parseStream (IO.FS.Stream.ofBuffer buffer)
    -- The kernel adds the constants of the quotient together when it meets `Quot`.
    let quotient := [`Quot.mk, `Quot.lift, `Quot.ind]
    let kernel ← (← Lean.mkEmptyEnvironment).toKernelEnv.replay
      (quotient.foldl (init := exported.constMap) (·.erase ·))
    return (exported, kernel) : IO _).toBaseIO
  match loaded with
  | .error error => return .error s!"The kernel of Lean refuses the image: {error}"
  | .ok (exported, kernel) =>
    -- The quotient that the kernel adds is the one that the image holds.
    let quotientMatches := (`Quot :: [`Quot.mk, `Quot.lift, `Quot.ind]).all fun name ↦
      match exported.constMap[name]?, kernel.find? name with
      | some held, some added => held == added
      | none, _ => true
      | some _, none => false
    unless quotientMatches do
      return .error "The image holds a quotient that the kernel of Lean does not add."
    let environment := Lean.Environment.ofKernelEnv kernel
    let valueOf := fun (name : Lean.Name) ↦ (environment.find? name).bind (·.value?)
    match Wiring.Grammar.ofEntries (valueOf ∘ Wiring.Grammar.imageName),
        valueOf Image.packageName with
    | some grammar, some (.lit (.strVal package)) =>
      return .ok {
        environment, grammar, package := package.toName, identity := Image.identityOf bytes }
    | _, _ => return .error "The image holds no grammar of the wiring of machines."

/-- Gives the text of a type of the values of a diagram, a product between its components, and every
other type as Lean prints it without notation. -/
def Image.printedOf (image : Image) : Nat → Lean.Expr → String
  | 0, type => toString type
  | fuel + 1, type =>
    match image.grammar.componentsOf type with
    | some (first, second) =>
      let firstText := image.printedOf fuel first
      s!"{if (image.grammar.componentsOf first).isSome then s!"({firstText})" else firstText} × \
        {image.printedOf fuel second}"
    | none => match type.getAppFn with
      | .const name _ => if type.getAppArgs.isEmpty then name.toString else toString type
      | _ => toString type

/-- Gives the natural number that the kernel of Lean reduces an expression to, or refuses where it
reduces to none or the fuel runs out. -/
def Image.naturalOf (image : Image) : Nat → Lean.Expr → Except String Nat
  | 0, _ => throw "the reduction of a natural number runs out of fuel"
  | _ + 1, .lit (.natVal value) => pure value
  | _ + 1, expression =>
    -- The kernel evaluates a shift of a closed natural number on its binary literal.
    let binary := Lean.mkApp2 (Lean.mkConst ``Nat.shiftRight) expression (Lean.mkRawNatLit 0)
    match Lean.Kernel.whnf image.environment {} binary with
    | .ok (.lit (.natVal value)) => pure value
    | .ok (.const ``Nat.zero _) => pure 0
    | .ok _ => throw "an expression reduces to no natural number"
    | .error error => throw (Image.describe error)

/-- Gives the natural numbers that a value of a type is read from, as expressions: of a rational
number whether its numerator is negative, the natural number that its numerator holds, and its
denominator, of a boolean which of the two values it is, and of a pair those of its components, or
refuses where the type is none of these or the fuel runs out. -/
def Image.naturalsOf (image : Image) : Nat → Lean.Expr → Lean.Expr → Except String (List Lean.Expr)
  | 0, _, _ => throw "the reduction of a value runs out of fuel"
  | fuel + 1, type, expression =>
    let natural := Lean.mkConst ``Nat
    let zero := Lean.mkConst ``Nat.zero
    let one := Lean.mkApp (Lean.mkConst ``Nat.succ) zero
    match image.grammar.componentsOf type, image.grammar.rational.constName?,
        image.grammar.product.constName? with
    | some (firstType, secondType), _, some product =>
      return (← image.naturalsOf fuel firstType (.proj product 0 expression)) ++
        (← image.naturalsOf fuel secondType (.proj product 1 expression))
    | none, some rational, _ =>
      if type == image.grammar.boolean then
        -- The recursor of the booleans gives a natural number for every value of the booleans.
        match image.grammar.boolean.constName?.bind image.environment.find? with
        | some (.inductInfo booleans) => do
          unless booleans.levelParams.isEmpty && booleans.numParams + booleans.numIndices == 0 do
            throw "the type has no value"
          let values := booleans.ctors.map fun constructor ↦
            if Lean.mkConst constructor == image.grammar.booleanFalse then zero
            else if Lean.mkConst constructor == image.grammar.booleanTrue then one
            else Lean.mkApp (Lean.mkConst ``Nat.succ) one
          pure [Lean.mkAppN (Lean.mkConst (Lean.mkRecName booleans.name) [Lean.Level.one])
            (#[Lean.mkLambda `_ .default type natural] ++ values ++ #[expression])]
        | _ => throw "the type has no value"
      else if type != image.grammar.rational then throw "the type has no value" else
      -- The recursor of the integers gives a natural number for every numerator.
      let ofNumerator := fun (nonNegative negative : Lean.Expr) ↦
        Lean.mkApp4 (Lean.mkConst ``Int.rec [Lean.Level.one])
          (Lean.mkLambda `_ .default (Lean.mkConst ``Int) natural)
          (Lean.mkLambda `value .default natural nonNegative)
          (Lean.mkLambda `value .default natural negative) (.proj rational 0 expression)
      pure [ofNumerator zero one, ofNumerator (.bvar 0) (.bvar 0), .proj rational 1 expression]
    | _, _, _ => throw "the type has no value"

/-- Gives the natural numbers that the kernel of Lean reduces expressions to, by one reduction of
one term, so that the kernel reduces once what the expressions share, or refuses where an
expression reduces to none or the fuel runs out. The term takes the natural numbers one after
another by the recursor of the natural numbers, which reduces each, and gives the function that
applies its argument to all of them. -/
def Image.forcedOf (image : Image) (fuel : Nat) (expressions : List Lean.Expr) :
    Except String (List Nat) := do
  let natural := Lean.mkConst ``Nat
  let count := expressions.length
  let taker := (List.replicate count natural).foldr (Lean.mkForall `_ .default) natural
  let result := Lean.mkForall `take .default taker natural
  let rest := Lean.mkForall `value .default natural result
  let step := Lean.mkForall `rest .default rest result
  let zero := Lean.mkLambda `rest .default rest (Lean.mkApp (.bvar 0) (Lean.mkConst ``Nat.zero))
  let successor := Lean.mkLambda `predecessor .default natural (Lean.mkLambda `_ .default step
    (Lean.mkLambda `rest .default rest
      (Lean.mkApp (.bvar 0) (Lean.mkApp (Lean.mkConst ``Nat.succ) (.bvar 2)))))
  let all := Lean.mkLambda `take .default taker
    (Lean.mkAppN (.bvar 0) ((List.range count).reverse.map (.bvar <| · + 1)).toArray)
  let term := expressions.foldr (fun expression rest ↦
    Lean.mkApp5 (Lean.mkConst ``Nat.rec [Lean.Level.one]) (Lean.mkLambda `_ .default natural step)
      zero successor expression (Lean.mkLambda `value .default natural rest)) all
  -- The kernel of Lean checks the term before it reduces it, as the reduction checks no type.
  if let .error error := Lean.Kernel.check image.environment {} term then
    throw (Image.describe error)
  match Lean.Kernel.whnf image.environment {} term with
  | .ok (.lam _ _ body _) =>
    unless body.getAppFn == .bvar 0 && body.getAppNumArgs == count do
      throw "an expression reduces to no natural number"
    body.getAppArgs.toList.mapM (image.naturalOf fuel)
  | .ok _ => throw "an expression reduces to no natural number"
  | .error error => throw (Image.describe error)

/-- Gives the value of a type that natural numbers hold, as {name}`Image.naturalsOf` gives them,
with the natural numbers after it, or refuses where they hold none or the fuel runs out. -/
def Image.readOf (image : Image) : Nat → Lean.Expr → List Nat → Except String (Value × List Nat)
  | 0, _, _ => throw "the reduction of a value runs out of fuel"
  | fuel + 1, type, naturals =>
    match image.grammar.componentsOf type with
    | some (firstType, secondType) => do
      let (first, naturals) ← image.readOf fuel firstType naturals
      let (second, naturals) ← image.readOf fuel secondType naturals
      return (.pair first second, naturals)
    | none =>
      if type == image.grammar.boolean then
        match naturals with
        | 0 :: naturals => pure (.boolean false, naturals)
        | 1 :: naturals => pure (.boolean true, naturals)
        | _ => throw "the boolean reduces to neither value"
      else match naturals with
        | 0 :: numerator :: denominator :: naturals =>
          pure (.rational numerator denominator, naturals)
        | _ :: numerator :: denominator :: naturals =>
          pure (.rational (-(numerator : Int) - 1) denominator, naturals)
        | _ => throw "the numerator reduces to no integer"

/-- Gives the values that the kernel of Lean reduces expressions of one type to, a rational number
by its numerator and its denominator, a boolean by the value of the booleans that it reduces to,
and a pair by its components, all by one reduction, or refuses where the type is none of these or
the fuel runs out. -/
def Image.valuesOf (image : Image) (fuel : Nat) (type : Lean.Expr) (expressions : List Lean.Expr) :
    Except String (List Value) := do
  let naturals ← image.forcedOf fuel (← expressions.mapM (image.naturalsOf fuel type)).flatten
  let (values, _) ← expressions.foldlM (init := (#[], naturals)) fun (values, naturals) _ ↦ do
    let (value, naturals) ← image.readOf fuel type naturals
    return (values.push value, naturals)
  return values.toList

/-- Gives the term of a box of an operation, the types of its machine, its state, and its input
ports with the type of the operand of each: the machine of the function that applies the definition
of the image that holds the operation to the components of its input, the right-nested pair of its
operands, a port for every binder of the definition by the name of the binder, upon the one value
of the type of one value, or refuses with the reason. -/
def Image.operationOf (image : Image) (box : Design.Box) (operation : String) :
    Except DesignRefusal (Lean.Expr × Wiring.Leaf × Lean.Expr × List (String × Lean.Expr)) := do
  let grammar := image.grammar
  if let some (parameter, _) := box.parameters.find? (!·.2.toList.all Char.isWhitespace) then
    throw (.elaborationUnavailable box.id parameter)
  let some (.defnInfo information) :=
      image.environment.find? (Wiring.operationImageName operation)
    | throw (.unknownPrimitive box.id box.primitive)
  let noOperation := DesignRefusal.untranslatable box.id
    s!"`{box.primitive}` is no operation of its operands."
  let some (machine, ports, input, value) :=
      grammar.machineOf information.value information.type
    | throw noOperation
  return (machine, { input, output := value, state := grammar.unit }, grammar.unitValue, ports)

/-- Gives the term of a leaf box, the types of its machine, and its state: the definition of the
image that its primitive names under the namespace of the boxes, applied to the term of the value
of every parameter, its state the one value of the type of one value or the value of its parameter
{lit}`state`, or refuses with the reason. -/
def Image.leafOf (image : Image) (box : Design.Box) :
    Except DesignRefusal (Lean.Expr × Wiring.Leaf × Lean.Expr) := do
  let grammar := image.grammar
  if let some (parameter, _) := box.parameters.find? (!·.2.toList.all Char.isWhitespace) then
    throw (.elaborationUnavailable box.id parameter)
  let name := image.package ++ box.primitive.toName
  let some information := image.environment.find? name
    | throw (.unknownPrimitive box.id box.primitive)
  let fuel := Value.depth
  -- The monad of the machine of a function and its instances, the arguments of the combinator
  -- after its inputs and its outputs, which a leaf takes for its implicit binders, in order.
  let monad := (Lean.mkApp2 grammar.ofFunction grammar.unit grammar.unit).headBeta.getAppArgs.toList
    |>.drop 2
  -- Every explicit binder of the definition is a parameter, which a value takes.
  let rec apply : Nat → List Lean.Expr → Lean.Expr → Lean.Expr → Except DesignRefusal Lean.Expr
    | 0, _, _, _ => throw (.untranslatable box.id s!"`{box.primitive}` takes too many parameters.")
    | fuel + 1, monad, term, .forallE parameter expected body binder => do
      if !binder.isExplicit then
        let argument :: rest := monad
          | throw (.untranslatable box.id
              s!"`{box.primitive}` takes a parameter that no value fixes.")
        return ← apply fuel rest (Lean.mkApp term argument) (body.instantiate1 argument)
      let some value := box.values.lookup parameter.toString
        | throw (.missingParameter box.id parameter.toString)
      let printed := image.printedOf fuel expected
      let (argument, type) ← (grammar.valueOf value).mapError
        (.parameterType box.id parameter.toString printed ·)
      unless type == expected do
        throw (.parameterType box.id parameter.toString printed
          s!"The value is of `{image.printedOf fuel type}`.")
      apply fuel monad (Lean.mkApp term argument) (body.instantiate1 argument)
    | _, _, term, _ => pure term
  let term ← apply fuel monad (Lean.mkConst name (information.levelParams.map fun _ ↦ .zero))
    information.type
  let type ← (Lean.Kernel.check image.environment {} term).mapError
    (.kernelRefusal box.id <| Image.describe ·)
  let noMachine := DesignRefusal.untranslatable box.id
    s!"`{box.id}` gives no Mealy machine at the identity monad."
  -- The type of the machine of a function, whose arguments after its inputs and its outputs are the
  -- monad and its instances.
  let some (.forallE _ _ machineType _) := (Lean.Kernel.check image.environment {}
      (Lean.mkApp2 grammar.ofFunction grammar.unit grammar.unit).headBeta).toOption
    | throw noMachine
  unless type.getAppFn == machineType.getAppFn &&
      type.getAppNumArgs == machineType.getAppNumArgs &&
      type.getAppArgs.extract 2 == machineType.getAppArgs.extract 2 do
    throw noMachine
  let (some input, some output) := (type.getAppArgs[0]?, type.getAppArgs[1]?) | throw noMachine
  -- The state space, the first field of the structure that the type of the machine unfolds to.
  let some (.const bundle _) := ((Lean.Kernel.whnf image.environment {} type).toOption.map
      (·.getAppFn) : Option Lean.Expr)
    | throw noMachine
  let some carrier := (Lean.Kernel.whnf image.environment {} (.proj bundle 0 term)).toOption
    | throw noMachine
  let state ← if carrier == grammar.unit then pure grammar.unitValue else
    match box.values.lookup "state" with
    | none => throw (.missingParameter box.id "state")
    | some value => do
      let printed := image.printedOf fuel carrier
      let (state, type) ← (grammar.valueOf value).mapError (.parameterType box.id "state" printed ·)
      unless type == carrier do
        throw (.parameterType box.id "state" printed
          s!"The value is of `{image.printedOf fuel type}`.")
      pure state
  return (term, { input, output, state := carrier }, state)

/-- Gives the term of the value of a parameter of a box at a type, where the type is given, or
refuses with the reason where the parameter holds a text, holds no value, or holds a value of
another type. -/
def Image.parameterOf (image : Image) (box : Design.Box) (parameter : String)
    (expected : Option Lean.Expr) : Except DesignRefusal (Lean.Expr × Lean.Expr) := do
  if !((box.parameters.lookup parameter).getD "").toList.all Char.isWhitespace then
    throw (.elaborationUnavailable box.id parameter)
  let some value := box.values.lookup parameter | throw (.missingParameter box.id parameter)
  let printed := (expected.map (image.printedOf Value.depth)).getD "a value"
  let (term, type) ← (image.grammar.valueOf value).mapError
    (.parameterType box.id parameter printed ·)
  if let some expected := expected then
    unless type == expected do
      throw (.parameterType box.id parameter printed
        s!"The value is of `{image.printedOf Value.depth type}`.")
  return (term, type)

/-- A diagram of signals that the kernel of Lean checks: its compilation, the ids of its leaf boxes
in the order of its boxes, the ids of the boxes of operations among them, the term of the stream of
its inputs, the types of its checked terms as Lean prints them, and its run. -/
structure Image.Diagram where
  /-- The compilation of the diagram. -/
  compiled : Wiring.Compiled
  /-- The ids of the leaf boxes, in the order of the boxes. -/
  leaves : List String
  /-- The ids of the boxes of operations, in the order of the boxes. -/
  operations : List String
  /-- The term of the stream of the inputs. -/
  inputs : Lean.Expr
  /-- The types of the checked terms as Lean prints them, by the ids of their boxes. -/
  types : List (String × String)
  /-- The run of the diagram. -/
  run : Design.Run

/-- Gives a diagram of signals that the kernel of Lean checks, its run the first values of its
outputs that the kernel of Lean computes, or refuses with the reasons. -/
def Image.diagramOf (image : Image) (design : Design) :
    Except (List DesignRefusal) Image.Diagram := do
  let grammar := image.grammar
  let fuel := Value.depth
  let plumbing := ["Wiring.input", "Wiring.output", "Wiring.delay", "Wiring.constant",
    "Wiring.pair", "Wiring.first", "Wiring.second"]
  -- The leaves, the operations among them with their ports, and the inputs, every refusal of every
  -- box before any compilation.
  let leaves := (design.boxes.filter (!plumbing.contains ·.primitive)).map fun box ↦
    (box.id, (match Wiring.operationOf? box.primitive with
      | some operation => (image.operationOf box operation).map fun (term, leaf, state, ports) ↦
        ((term, leaf, state), some ports)
      | none => (image.leafOf box).map (·, none) :
        Except DesignRefusal ((Lean.Expr × Wiring.Leaf × Lean.Expr) ×
          Option (List (String × Lean.Expr)))))
  let inputs := (design.boxes.filter (·.primitive == "Wiring.input")).map fun box ↦
    (box.id, image.parameterOf box "inputs" none >>= fun (stream, type) ↦ match type with
      | .app _ element => pure (stream, element)
      | _ => throw (.parameterType box.id "inputs" "a stream" "The value is no stream."))
  -- The value of every constant, at the type that the value gives.
  let constants := (design.boxes.filter (·.primitive == "Wiring.constant")).map fun box ↦
    (box.id, image.parameterOf box "value" none)
  let refusals := (leaves.filterMap fun (_, result) ↦ match result with
      | .error refusal => some refusal
      | .ok _ => none) ++
    (inputs.filterMap fun (_, result) ↦ match result with
      | .error refusal => some refusal
      | .ok _ => none) ++
    constants.filterMap fun (_, result) ↦ match result with
      | .error refusal => some refusal
      | .ok _ => none
  unless refusals.isEmpty do throw refusals
  let operations := leaves.filterMap fun (id, result) ↦ (result.toOption.bind (·.2)).map (id, ·)
  let leaves := leaves.filterMap fun (id, result) ↦ result.toOption.map ((id, ·.1))
  let inputs := inputs.filterMap fun (id, result) ↦ result.toOption.map (id, ·)
  let types : Wiring.Leaves := {
    machines := leaves.map fun (id, _, leaf, _) ↦ (id, leaf)
    inputs := inputs.map fun (id, _, element) ↦ (id, element)
    operations
    constants := constants.filterMap fun (id, result) ↦ result.toOption.map (id, ·) }
  let compiled ← (Wiring.compile grammar types design).mapError fun
    | .design refusal => [refusal]
    | .wireMismatch box port actual expected =>
      [.wireMismatch box port (image.printedOf fuel actual) (image.printedOf fuel expected)]
    | .notAPair box port type => [.notAPair box port (image.printedOf fuel type)]
  -- The initial value of every delay at the type that the compilation gives it.
  let initials := compiled.delays.map fun (id, type) ↦
    (id, (match design.boxes.find? (fun (box : Design.Box) ↦ box.id == id) with
      | some box => (image.parameterOf box "initial" (some type)).map Prod.fst
      | none => .error (.missingParameter id "initial") : Except DesignRefusal Lean.Expr))
  let refusals := initials.filterMap fun (_, result) ↦ match result with
    | .error refusal => some refusal
    | .ok _ => none
  unless refusals.isEmpty do throw refusals
  let initials := initials.filterMap fun (id, result) ↦ result.toOption.map (id, ·)
  -- The closed terms of the machine, the state, the inputs, and the outputs.
  let fault := fun (box : String) ↦ [DesignRefusal.untranslatable box
    s!"The compilation of `{design.name}` gives `{box}` no term."]
  let some (machine, input, output) := Wiring.Term.toExpr grammar types
      (fun id ↦ (leaves.lookup id).map (·.1)) compiled.term
    | throw (fault "machine")
  let some (state, stateType) := Wiring.State.toExpr grammar types compiled.delays
      (fun id ↦ (leaves.lookup id).map (·.2.2)) (initials.lookup ·) compiled.state
    | throw (fault "state")
  let some (stream, _) :=
      grammar.inputsOf (compiled.inputs.filterMap fun id ↦ inputs.lookup id)
    | throw (fault "inputs")
  let outputs := Lean.mkApp3 (Lean.mkApp2 grammar.behavior input output) machine state stream
  -- The kernel of Lean checks every term: the outputs hold the machine, the state, and the inputs,
  -- so their check is the check of all four, and the check of each alone names the one it refuses.
  if (Lean.Kernel.check image.environment {} outputs).toOption.isNone then
    for (box, term) in [("machine", machine), ("state", state), ("inputs", stream),
        ("outputs", outputs)] do
      if let .error error := Lean.Kernel.check image.environment {} term then
        throw [DesignRefusal.kernelRefusal box (Image.describe error)]
  let values ← (image.valuesOf fuel output
      ((List.range 5).map fun index ↦ Lean.mkApp outputs (Lean.mkNatLit index))).mapError
      fun reason ↦ [DesignRefusal.untranslatable "outputs" s!"The kernel of Lean computes no value \
        of the outputs: {reason}."]
  let machineText := fun (input output : Lean.Expr) ↦
    s!"MealyMachine ({image.printedOf fuel input}) ({image.printedOf fuel output}) Id"
  let printed := leaves.map (fun (id, _, leaf, _) ↦ (id, machineText leaf.input leaf.output)) ++
    [("machine", machineText input output), ("state", image.printedOf fuel stateType),
      ("inputs", s!"Stream' ({image.printedOf fuel compiled.input})"),
      ("outputs", s!"Stream' ({image.printedOf fuel output})")]
  -- The type of the values of every type of the plumbing, as every signal carries a rational
  -- number, a boolean, the one value, or a pair of them.
  let valueTypes ← (grammar.valueTypesOf compiled.term).mapError fun type ↦
    [DesignRefusal.untranslatable "machine" s!"The plumbing of `{design.name}` carries \
      `{image.printedOf fuel type}`, which is no type of a signal."]
  return {
    compiled
    leaves := leaves.map (·.1)
    operations := operations.map (·.1)
    inputs := stream
    types := printed
    run := {
      term := compiled.term
      valueTypes
      state := compiled.state
      inputs := compiled.inputs
      outputs := values } }

/-- Gives the diagnostics of a diagram of signals of a name whose file holds a text, checked against
the image. -/
def Image.check (image : Image) (name text : String) : Design.Diagnostics :=
  match (Design.read name text).map Design.unfold with
  | .error refusal => { design := name, refusals := [refusal], types := [], terms := [] }
  | .ok design => match image.diagramOf design with
    | .ok diagram =>
      { design := name, refusals := [], types := diagram.types, terms := [], run := diagram.run }
    | .error refusals => { design := name, refusals, types := [], terms := [] }

end Translator
