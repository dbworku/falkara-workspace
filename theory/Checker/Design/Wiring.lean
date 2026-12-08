/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Read
public import Lean.Expr

meta import Mathlib.Init -- shake: keep

/-!
# Wiring

The module defines the compiler of a diagram of signals into a term of the grammar of the wiring of
machines, and the term of Lean that a term of the grammar takes. A diagram of signals is a design,
{lit}`<Name>.wiring.json`, whose wires carry the signals of its boxes: every input of the diagram,
every machine of a box, a leaf, every operation of a box, the machine of the function that applies
the operation to the operands at its input ports, every constant, which gives the value of its
parameter at every step, and the plumbing of pairs, each a step of the signals, and every delay,
which gives at every step the value that its input took at the step before, from an initial value.
The term of a diagram is the feedback of all its delays around the machine of one step, which runs
the leaves one after another, every leaf beside the environment of the signals before it that are
still read, of the inputs, the values that the delays give, and the outputs of the leaves before it,
and gives the outputs of the diagram and the next values of its delays, or that machine alone where
the diagram has no delay. The compiler refuses a box of an unknown primitive, a wire to an unknown
port, an input port without a wire, a diagram without an input or without an output, a loop of wires
through no delay, a type that no wire fixes, a component of a value that is no pair, and a wire that
carries a type that the port of its leaf does not take. The module defines as well the term of Lean
of a value of a parameter, by the constants of the values that the grammar holds, the entries of the
grammar, by which the image of the checker holds it as definitions, and the JSON of a term and of a
state without their types, which the editor runs.

## Implementation Notes

The compiler and the term of Lean are functions of data alone, which neither elaborate nor reduce:
the elaboration of the leaves gives their types, the grammar gives the constants of the combinators,
which the program {lit}`palette` finds by the rules of the translator, and every type is a closed
term of Lean, which the compiler compares by syntactic equality. The kernel of Lean checks the term
of Lean, so a term that the kernel refuses is a fault of the compiler rather than of the diagram.

The term takes the shortest total form: every plumbing of the environment is a function of one
selection of it, so the fan-out, the dropping, the crossing, and the grouping of the signals take no
case of their own, and every leaf runs once per step, in the order of the boxes of the file within a
round of the order, which is the order of their effects in a monad. A shorter term of the same
behavior exists, and the laws of the identity machine and of the series make any two such terms
behave alike.

The environment is the right-nested product of the inputs and of the values of the delays, and after
every leaf the pair of the signals that a box after the leaf or the end reads, and of the output of
the leaf, or that output alone where none is read, each grouping taking the boxes in the order of
the file. The signals that nothing reads any more are dropped once they outnumber those that are
read, as a drop writes every signal it keeps anew, so that the environment stays within twice as
wide as the signals that live across a leaf, rather than as long as the leaves before it, and a
diagram whose signals live briefly takes a term that grows with the diagram rather than with its
square. The state of the term is the unit for every
machine of a function and every identity, the state of a box for a leaf, a pair for two machines in
series or side by side, and the pair of the state of the machine of one step and the initial values
of the delays for the feedback.
-/

public section

namespace Translator.Wiring

/-- A function of plumbing, which gives a value from its argument by its components. -/
inductive Selection where
  /-- The argument. -/
  | whole
  /-- The first component of the value of a selection. -/
  | first (of : Selection)
  /-- The second component of the value of a selection. -/
  | second (of : Selection)
  /-- The pair of the values of two selections. -/
  | pair (first second : Selection)
  /-- The value of a constant box, by the id of the box, whatever the argument. -/
  | constant (id : String)
  deriving Repr, BEq, Inhabited

/-- A term of the grammar of the wiring of machines, whose types are closed types of Lean. -/
inductive Term where
  /-- The machine of a leaf box, by the id of the box. -/
  | box (id : String)
  /-- The identity machine of a type. -/
  | identity (type : Lean.Expr)
  /-- The machine of a function of plumbing upon a domain. -/
  | ofFunction (domain : Lean.Expr) (selection : Selection)
  /-- Two machines in series. -/
  | series (first second : Term)
  /-- Two machines side by side. -/
  | parallel (first second : Term)
  /-- The machine that feeds back the second part of every output of a machine. -/
  | feedback (body : Term)
  deriving Repr, BEq, Inhabited

/-- Whether a machine passes its entire input through without state. -/
@[expose] def Term.passesInput : Term → Bool
  | .identity _ | .ofFunction _ .whole => true
  | _ => false

/-- Places two machines in series, eliding the unit state of identity plumbing. -/
@[expose] def Term.seriesOf (first second : Term) : Term :=
  if first.passesInput then second else if second.passesInput then first else .series first second

/-- The state that a term starts from, by the boxes of its diagram. -/
inductive State where
  /-- The one state of a machine of a function or of an identity machine. -/
  | unit
  /-- The state of a leaf box, by the id of the box. -/
  | box (id : String)
  /-- The initial value of a delay box, by the id of the box. -/
  | delay (id : String)
  /-- The pair of two states. -/
  | pair (first second : State)
  deriving Repr, BEq, Inhabited

/-- The types of the machine of a leaf box, each a closed type of Lean. -/
structure Leaf where
  /-- The type of the inputs of the machine. -/
  input : Lean.Expr
  /-- The type of the outputs of the machine. -/
  output : Lean.Expr
  /-- The type of the states of the machine. -/
  state : Lean.Expr
  deriving Repr, BEq, Inhabited

/-- What the elaboration of the boxes of a diagram gives the compiler: the types of the machine of
every leaf box and the type of the elements of the stream of every input box, by the ids of the
boxes. -/
structure Leaves where
  /-- The types of the machine of every leaf box. -/
  machines : List (String × Leaf)
  /-- The type of the elements of the stream of every input box. -/
  inputs : List (String × Lean.Expr)
  /-- The leaf boxes of operations by their ids, each with the input ports of its box and the type
  of the operand that each takes, whose machine takes the operands of its operation, in the order
  of the ports, as the right-nested pair of their values. -/
  operations : List (String × List (String × Lean.Expr)) := []
  /-- The term and the type of the value of every constant box. -/
  constants : List (String × Lean.Expr × Lean.Expr) := []
  deriving Repr, BEq

/-- The constants of the grammar, each a closed term of Lean: the type of one value and its value,
the product, the pair and its components, the zip of two streams, every combinator at the monad of
the diagram with its instances, as a function of the type parameters of the combinator in the order
of its binders, the behavior of a machine, and the constants of the values: the rational numbers,
the numeral, the negation and the fraction of natural numbers, the streams, the stream that opens
with a value and the stream of one value forever, and the booleans and their two values. -/
structure Grammar where
  /-- The type of one value. -/
  unit : Lean.Expr
  /-- The one value of the type of one value. -/
  unitValue : Lean.Expr
  /-- The product of two types. -/
  product : Lean.Expr
  /-- The pair of two values, by the types of its components. -/
  pair : Lean.Expr
  /-- The first component of a pair, by the types of its components. -/
  first : Lean.Expr
  /-- The second component of a pair, by the types of its components. -/
  second : Lean.Expr
  /-- The zip of two streams by a function, by the types of the elements and of the values. -/
  zip : Lean.Expr
  /-- The identity machine, as a function of its type. -/
  identity : Lean.Expr
  /-- The machine of a function, as a function of its domain and its codomain. -/
  ofFunction : Lean.Expr
  /-- Two machines in series, as a function of the inputs, the middle, and the outputs. -/
  series : Lean.Expr
  /-- Two machines side by side, as a function of the inputs and the outputs of each. -/
  parallel : Lean.Expr
  /-- The feedback, as a function of the inputs, the outputs, and the values fed back. -/
  feedback : Lean.Expr
  /-- The behavior of a machine, as a function of its inputs and its outputs. -/
  behavior : Lean.Expr
  /-- The type of the rational numbers. -/
  rational : Lean.Expr
  /-- The rational number of a natural number, as a function of the natural number. -/
  natural : Lean.Expr
  /-- The negation of a rational number, as a function of the number. -/
  negate : Lean.Expr
  /-- The fraction of two natural numbers, as a function of the numerator and the denominator. -/
  fraction : Lean.Expr
  /-- The type of the streams, as a function of the type of the elements. -/
  stream : Lean.Expr
  /-- The stream that opens with a value, by the type of the elements. -/
  cons : Lean.Expr
  /-- The stream of one value forever, by the type of the elements. -/
  constant : Lean.Expr
  /-- The type of the booleans. -/
  boolean : Lean.Expr
  /-- The boolean that holds. -/
  booleanTrue : Lean.Expr
  /-- The boolean that does not hold. -/
  booleanFalse : Lean.Expr
  deriving Repr, BEq

/-- The names of the fields of the grammar, in the order of the structure. -/
def Grammar.fields : List String :=
  ["unit", "unitValue", "product", "pair", "first", "second", "zip", "identity", "ofFunction",
    "series", "parallel", "feedback", "behavior", "rational", "natural", "negate", "fraction",
    "stream", "cons", "constant", "boolean", "booleanTrue", "booleanFalse"]

/-- Gives the value of every field of the grammar by its name, in the order of
{name}`Grammar.fields`. -/
def Grammar.entries (grammar : Grammar) : List (String × Lean.Expr) :=
  Grammar.fields.zip [grammar.unit, grammar.unitValue, grammar.product, grammar.pair,
    grammar.first, grammar.second, grammar.zip, grammar.identity, grammar.ofFunction,
    grammar.series, grammar.parallel, grammar.feedback, grammar.behavior, grammar.rational,
    grammar.natural, grammar.negate, grammar.fraction, grammar.stream, grammar.cons,
    grammar.constant, grammar.boolean, grammar.booleanTrue, grammar.booleanFalse]

/-- Gives the grammar whose every field takes the value that a function gives at its name, or none
where it gives none for a field. -/
def Grammar.ofEntries (valueOf : String → Option Lean.Expr) : Option Grammar := do
  return {
    unit := ← valueOf "unit", unitValue := ← valueOf "unitValue", product := ← valueOf "product"
    pair := ← valueOf "pair", first := ← valueOf "first", second := ← valueOf "second"
    zip := ← valueOf "zip", identity := ← valueOf "identity", ofFunction := ← valueOf "ofFunction"
    series := ← valueOf "series", parallel := ← valueOf "parallel"
    feedback := ← valueOf "feedback", behavior := ← valueOf "behavior"
    rational := ← valueOf "rational", natural := ← valueOf "natural"
    negate := ← valueOf "negate", fraction := ← valueOf "fraction", stream := ← valueOf "stream"
    cons := ← valueOf "cons", constant := ← valueOf "constant", boolean := ← valueOf "boolean"
    booleanTrue := ← valueOf "booleanTrue", booleanFalse := ← valueOf "booleanFalse" }

/-- The grammar that its entries give is the grammar itself, so the image of the checker, which
holds the entries, holds the whole grammar. -/
theorem Grammar.ofEntries_entries (grammar : Grammar) :
    Grammar.ofEntries (grammar.entries.lookup ·) = some grammar := by
  cases grammar
  rfl

/-- Gives the name of the definition of the image of the checker that holds a field of the
grammar. -/
def Grammar.imageName (field : String) : Lean.Name :=
  .str `Checker.Image field

/-- Gives the term of Lean of a value with its type, a rational number as the numeral of a natural
number or the fraction of two, in lowest terms, negated where it is negative, and a boolean as one
of the two values of the booleans, or refuses with the
reason where a denominator is zero or the values of a stream take two types. -/
def Grammar.valueOf (grammar : Grammar) : Value → Except String (Lean.Expr × Lean.Expr)
  | .rational numerator denominator =>
    if denominator == 0 then throw "a rational number takes a positive denominator" else
    let divisor := numerator.natAbs.gcd denominator
    let magnitude := if denominator / divisor == 1 then
        Lean.mkApp grammar.natural (Lean.mkRawNatLit (numerator.natAbs / divisor))
      else Lean.mkApp2 grammar.fraction (Lean.mkRawNatLit (numerator.natAbs / divisor))
        (Lean.mkRawNatLit (denominator / divisor))
    let signed := if numerator < 0 then Lean.mkApp grammar.negate magnitude.headBeta
      else magnitude
    pure (signed.headBeta, grammar.rational)
  | .boolean value =>
    pure (if value then grammar.booleanTrue else grammar.booleanFalse, grammar.boolean)
  | .pair first second => do
    let (firstValue, firstType) ← grammar.valueOf first
    let (secondValue, secondType) ← grammar.valueOf second
    return (Lean.mkApp4 grammar.pair firstType secondType firstValue secondValue,
      Lean.mkApp2 grammar.product firstType secondType)
  | .stream opening rest => do
    let (restValue, element) ← grammar.valueOf rest
    let values ← opening.attach.mapM fun ⟨value, _⟩ ↦ do
      let (term, type) ← grammar.valueOf value
      unless type == element do throw "the values of a stream take one type"
      return term
    return (values.foldr (Lean.mkApp3 grammar.cons element) (Lean.mkApp2 grammar.constant element
      restValue), (Lean.mkApp grammar.stream element).headBeta)

/-- Gives the name of the operation that a primitive names, the name after {lit}`Operation.`, such
as {lit}`add` for {lit}`Operation.add`, or none where the primitive names no operation. -/
def operationOf? (primitive : String) : Option String :=
  if primitive.startsWith "Operation." then some (primitive.drop "Operation.".length).copy
  else none

/-- Gives the name of the definition of the image of the checker that holds an operation by its
name, such as {lit}`Checker.Image.Operation.add` for {lit}`add`. -/
def operationImageName (operation : String) : Lean.Name :=
  .str `Checker.Image.Operation operation

/-- Gives the name of the definition of the image of the checker that holds the term of the core of
the machine of an operation as the JSON of the term, by the name of the operation, such as
{lit}`Checker.Image.Core.add` for {lit}`add`. -/
def operationCoreName (operation : String) : Lean.Name :=
  .str `Checker.Image.Core operation

/-- The fields of the grammar that the term of the core of a machine names by the declarations of
their combinators. -/
def Grammar.combinators : List String :=
  ["identity", "ofFunction", "series", "parallel", "feedback", "behavior"]

/-- Gives the name of the definition of the image of the checker that holds the reference of the
core to the declaration of the combinator of a field of the grammar as the JSON of the reference,
such as {lit}`Checker.Image.Reference.series` for {lit}`series`. -/
def Grammar.referenceName (field : String) : Lean.Name :=
  .str `Checker.Image.Reference field

/-- Gives the operands of an operation, each by the name and the type of a binder of its term, a
function of its operands, in order, and the type of its value, given its term and its type, or none
where a type names an operand. -/
def operandsOf : Lean.Expr → Lean.Expr → Option (List (String × Lean.Expr) × Lean.Expr)
  | .lam name domain body _, .forallE _ _ result _ =>
    if domain.hasLooseBVars || result.hasLooseBVars then none else do
    let (rest, value) ← operandsOf body result
    return ((name.toString, domain) :: rest, value)
  | _, type => if type.hasLooseBVars then none else some ([], type)

/-- A diagram that the compiler compiles: its term, the types of its inputs and its outputs, the
state that the term starts from, the input boxes in the order of the product of its inputs, and the
delay boxes with their types in the order of the values that its feedback keeps. -/
structure Compiled where
  /-- The term of the diagram. -/
  term : Term
  /-- The type of the inputs of the diagram. -/
  input : Lean.Expr
  /-- The type of the outputs of the diagram. -/
  output : Lean.Expr
  /-- The state that the term starts from. -/
  state : State
  /-- The ids of the input boxes, in the order of the product of the inputs. -/
  inputs : List String
  /-- The ids of the delay boxes with their types, in the order of the values that the feedback
  keeps. -/
  delays : List (String × Lean.Expr)
  deriving Repr, BEq

/-- The topological schedule before the machine and its initial state are assembled. -/
structure Schedule where
  /-- Leaf stages in topological order. -/
  steps : List Term
  /-- Selects the outputs and next delay values from the last stage. -/
  last : Term
  /-- The initial values of the delays, where the schedule closes a feedback loop. -/
  loops : Option State
  /-- The type of the external input. -/
  input : Lean.Expr
  /-- The type of the external output. -/
  output : Lean.Expr
  /-- Input boxes in product order. -/
  inputs : List String
  /-- Delay boxes and their signal types in product order. -/
  delays : List (String × Lean.Expr)

/-- A refusal of the compiler: a refusal of a design that names no type, or one that names types of
Lean, which a refusal of a design takes as Lean prints them. -/
inductive Refusal where
  /-- A refusal of a design that names no type. -/
  | design (refusal : DesignRefusal)
  /-- A wire into the input of a leaf carries a type that the leaf does not take. -/
  | wireMismatch (box port : String) (actual expected : Lean.Expr)
  /-- A box takes a component of the value at a port of a type that is no product. -/
  | notAPair (box port : String) (type : Lean.Expr)
  deriving Repr, BEq

/-- The kind of a box of a diagram: an input, an output, a delay, a constant, the pair of two
values, the first or the second component of a pair, a leaf with the types of its machine, or an
operation with the types of its machine. -/
inductive Kind where
  /-- An input of the diagram, a source of a signal. -/
  | input
  /-- An output of the diagram, a sink of a signal. -/
  | output
  /-- A delay, which gives the value that its input took at the step before. -/
  | delay
  /-- A constant, which gives one value at every step. -/
  | constant
  /-- The pair of two signals. -/
  | pair
  /-- The first component of a signal that is a pair. -/
  | first
  /-- The second component of a signal that is a pair. -/
  | second
  /-- A leaf, the machine of a box. -/
  | leaf (leaf : Leaf)
  /-- An operation, the machine of the function that applies an operation to the operands at the
  input ports of its box, with the types of its machine and the type that every port takes. -/
  | operation (leaf : Leaf) (ports : List (String × Lean.Expr))
  deriving Repr, BEq

/-- Gives the input ports of a kind of box. -/
def Kind.inputs : Kind → List String
  | .input | .constant => []
  | .output => ["signal"]
  | .delay | .leaf _ => ["input"]
  | .pair => ["first", "second"]
  | .operation _ ports => ports.map (·.1)
  | .first | .second => ["pair"]

/-- Gives the output ports of a kind of box. -/
def Kind.outputs : Kind → List String
  | .input => ["signal"]
  | .output => []
  | .delay | .constant | .leaf _ | .operation _ _ => ["output"]
  | .pair => ["pair"]
  | .first | .second => ["value"]

/-- Gives the parameters that the checker reads of a box of a kind, beside those of the primitive of
a leaf: the stream of an input, the initial value of a delay, and the state that the machine of a
leaf starts from. -/
def Kind.parameters : Kind → List String
  | .input => ["inputs"]
  | .delay => ["initial"]
  | .constant => ["value"]
  | .leaf _ => ["state"]
  | .output | .pair | .first | .second | .operation _ _ => []

/-- Gives the two components of a product type, where the type is one. -/
def Grammar.componentsOf (grammar : Grammar) : Lean.Expr → Option (Lean.Expr × Lean.Expr)
  | .app (.app product first) second =>
    if product == grammar.product then some (first, second) else none
  | _ => none

/-- Gives the right-nested product of types, the type itself for one, and none for none. -/
def Grammar.productOf (grammar : Grammar) : List Lean.Expr → Option Lean.Expr
  | [] => none
  | [type] => some type
  | type :: rest => (grammar.productOf rest).map (Lean.mkApp2 grammar.product type)

/-- Gives the selections of the components of a right-nested product of a number of components that
a selection gives. -/
@[expose] def Selection.componentsOf : Nat → Selection → List Selection
  | 0, _ => []
  | 1, product => [product]
  | count + 2, product => .first product :: Selection.componentsOf (count + 1) (.second product)

/-- Gives the right-nested pair of selections, the selection itself for one, and none for none. -/
@[expose] def Selection.pairOf : List Selection → Option Selection
  | [] => none
  | [selection] => some selection
  | selection :: rest => (Selection.pairOf rest).map (.pair selection)

/-- Tells whether a selection reads its argument, as every selection but the value of a constant
box, and a pair of them, does. -/
def Selection.readsArgument : Selection → Bool
  | .whole | .first _ | .second _ => true
  | .pair left right => left.readsArgument || right.readsArgument
  | .constant _ => false

/-- Gives the selection that a selection gives where its argument is what another selection gives,
as the selections of the environment become once a leaf extends it. -/
@[expose] def Selection.rebase (base : Selection) : Selection → Selection
  | .whole => base
  | .first of => .first (Selection.rebase base of)
  | .second of => .second (Selection.rebase base of)
  | .pair left right => .pair (Selection.rebase base left) (Selection.rebase base right)
  | .constant id => .constant id

/-- Gives the term of Lean and the type of the value that a selection gives from a value of a type,
the value of a constant box as the leaves give it, or none where it takes a component of a value
that is no pair or the leaves give no constant box of its id. -/
def Grammar.selectionOf (grammar : Grammar) (leaves : Leaves) (type value : Lean.Expr) :
    Selection → Option (Lean.Expr × Lean.Expr)
  | .whole => some (value, type)
  | .first of => do
    let (pair, pairType) ← grammar.selectionOf leaves type value of
    let (first, second) ← grammar.componentsOf pairType
    return (Lean.mkApp3 grammar.first first second pair, first)
  | .second of => do
    let (pair, pairType) ← grammar.selectionOf leaves type value of
    let (first, second) ← grammar.componentsOf pairType
    return (Lean.mkApp3 grammar.second first second pair, second)
  | .pair first second => do
    let (firstValue, firstType) ← grammar.selectionOf leaves type value first
    let (secondValue, secondType) ← grammar.selectionOf leaves type value second
    return (Lean.mkApp4 grammar.pair firstType secondType firstValue secondValue,
      Lean.mkApp2 grammar.product firstType secondType)
  | .constant id => leaves.constants.lookup id

/-- Gives the term of the machine of an operation box, the machine of the function that applies an
operation to the components of its input, the right-nested pair of its operands, given the term of
the operation and the types of its operands and of its value, or none where it has no operand. -/
def Grammar.operationOf (grammar : Grammar) (operation : Lean.Expr) (operands : List Lean.Expr)
    (value : Lean.Expr) : Option Lean.Expr := do
  let input ← grammar.productOf operands
  let arguments ← (Selection.componentsOf operands.length .whole).mapM fun selection ↦
    (grammar.selectionOf { machines := [], inputs := [] } input (.bvar 0) selection).map (·.1)
  return (Lean.mkApp3 grammar.ofFunction input value
    (.lam `operands input (operation.beta arguments.toArray) .default)).headBeta

/-- Gives the machine of an operation, given its term and its type: the machine of the function
that applies the operation to the components of its input, with the operands of the operation, each
by the name and the type of a binder of its term, the type of its input, the right-nested pair of
its operands, and the type of its value, or none where it has no operand or a type names one. -/
def Grammar.machineOf (grammar : Grammar) (operation type : Lean.Expr) :
    Option (Lean.Expr × List (String × Lean.Expr) × Lean.Expr × Lean.Expr) := do
  let (ports, value) ← operandsOf operation type
  let input ← grammar.productOf (ports.map (·.2))
  let machine ← grammar.operationOf operation (ports.map (·.2)) value
  return (machine, ports, input, value)

/-- Gives the term of Lean of a term of the grammar with the types of its inputs and its outputs,
given the term of the machine of every leaf box by its id, or none where a box has no term or no
types. -/
def Term.toExpr (grammar : Grammar) (leaves : Leaves) (machines : String → Option Lean.Expr) :
    Term → Option (Lean.Expr × Lean.Expr × Lean.Expr)
  | .box id => do
    let leaf ← leaves.machines.lookup id
    return (← machines id, leaf.input, leaf.output)
  | .identity type => some ((Lean.mkApp grammar.identity type).headBeta, type, type)
  | .ofFunction domain selection => do
    let (body, codomain) ← grammar.selectionOf leaves domain (.bvar 0) selection
    return ((Lean.mkApp3 grammar.ofFunction domain codomain
      (.lam `value domain body .default)).headBeta, domain, codomain)
  | .series first second => do
    let (firstValue, input, middle) ← Term.toExpr grammar leaves machines first
    let (secondValue, _, output) ← Term.toExpr grammar leaves machines second
    return ((Lean.mkAppN grammar.series #[input, middle, output, firstValue, secondValue]).headBeta,
      input, output)
  | .parallel first second => do
    let (firstValue, firstInput, firstOutput) ← Term.toExpr grammar leaves machines first
    let (secondValue, secondInput, secondOutput) ← Term.toExpr grammar leaves machines second
    return ((Lean.mkAppN grammar.parallel
        #[firstInput, firstOutput, secondInput, secondOutput, firstValue, secondValue]).headBeta,
      Lean.mkApp2 grammar.product firstInput secondInput,
      Lean.mkApp2 grammar.product firstOutput secondOutput)
  | .feedback body => do
    let (value, input, output) ← Term.toExpr grammar leaves machines body
    let (outerInput, loop) ← grammar.componentsOf input
    let (outerOutput, _) ← grammar.componentsOf output
    return ((Lean.mkAppN grammar.feedback #[outerInput, outerOutput, loop, value]).headBeta,
      outerInput, outerOutput)

/-- Gives the term of Lean of a state with its type, given the state of every leaf box and the
initial value of every delay box by its id, or none where a box has none. -/
def State.toExpr (grammar : Grammar) (leaves : Leaves) (delays : List (String × Lean.Expr))
    (states initials : String → Option Lean.Expr) : State → Option (Lean.Expr × Lean.Expr)
  | .unit => some (grammar.unitValue, grammar.unit)
  | .box id => return (← states id, (← leaves.machines.lookup id).state)
  | .delay id => return (← initials id, ← delays.lookup id)
  | .pair first second => do
    let (firstValue, firstType) ← State.toExpr grammar leaves delays states initials first
    let (secondValue, secondType) ← State.toExpr grammar leaves delays states initials second
    return (Lean.mkApp4 grammar.pair firstType secondType firstValue secondValue,
      Lean.mkApp2 grammar.product firstType secondType)

/-- Gives the stream of the inputs of a diagram with the type of its elements, the right-nested zip
of the streams of its input boxes into pairs, each with the type of its elements, or none for
none. -/
def Grammar.inputsOf (grammar : Grammar) : List (Lean.Expr × Lean.Expr) →
    Option (Lean.Expr × Lean.Expr)
  | [] => none
  | [stream] => some stream
  | (stream, type) :: rest => do
    let (restStream, restType) ← grammar.inputsOf rest
    return (Lean.mkAppN grammar.zip #[type, restType, Lean.mkApp2 grammar.product type restType,
        Lean.mkApp2 grammar.pair type restType, stream, restStream],
      Lean.mkApp2 grammar.product type restType)

/-- Gives the state that a term starts from, given the state of the values that its feedback
keeps. -/
def Term.stateOf (loops : State) : Term → State
  | .box id => .box id
  | .identity _ | .ofFunction .. => .unit
  | .series first second | .parallel first second =>
    .pair (Term.stateOf loops first) (Term.stateOf loops second)
  | .feedback body => .pair (Term.stateOf loops body) loops

/-- Gives the kind of a box of a diagram, an operation or a leaf where the leaves give it types and
the plumbing of its primitive otherwise, or refuses where its primitive is neither. -/
def kindOf (leaves : Leaves) (box : Design.Box) : Except Refusal Kind :=
  match leaves.machines.lookup box.id, box.primitive with
  | some leaf, _ =>
    pure (match leaves.operations.lookup box.id with
      | some ports => .operation leaf ports
      | none => .leaf leaf)
  | none, "Wiring.input" => pure .input
  | none, "Wiring.output" => pure .output
  | none, "Wiring.delay" => pure .delay
  | none, "Wiring.constant" => pure .constant
  | none, "Wiring.pair" => pure .pair
  | none, "Wiring.first" => pure .first
  | none, "Wiring.second" => pure .second
  | none, primitive => throw (.design (.unknownPrimitive box.id primitive))

/-- Gives the type of the value at every output port of the boxes of a diagram, by its box and its
port, round after round, a round for a step of the fuel, each typing every port whose wires carry
typed values, or refuses where a box takes a component of a value that is no pair. -/
def typesOf (grammar : Grammar) (leaves : Leaves) (design : Design)
    (kinds : List (String × Kind)) :
    Nat → List ((String × String) × Lean.Expr) →
      Except Refusal (List ((String × String) × Lean.Expr))
  | 0, known => pure known
  | fuel + 1, known => do
    -- The type that the wire into an input port of a box carries, where it is known.
    let typeAt := fun (box port : String) ↦ (do
      let wire ← design.wires.find? fun wire ↦ wire.to.box == box && wire.to.port == port
      known.lookup (wire.from.box, wire.from.port) : Option Lean.Expr)
    let found ← design.boxes.filterMapM fun box ↦ do
      let some kind := kinds.lookup box.id | return none
      let some port := kind.outputs.head? | return none
      if (known.lookup (box.id, port)).isSome then return none
      let type ← match kind with
        | .input => pure (leaves.inputs.lookup box.id)
        | .constant => pure ((leaves.constants.lookup box.id).map (·.2))
        | .leaf leaf | .operation leaf _ => pure (some leaf.output)
        | .output => pure none
        | .delay => pure (typeAt box.id "input")
        | .pair =>
          pure ((typeAt box.id "first").bind fun first ↦
            (typeAt box.id "second").map (Lean.mkApp2 grammar.product first))
        | .first | .second =>
          match typeAt box.id "pair" with
          | none => pure none
          | some pairType =>
            match grammar.componentsOf pairType, kind with
            | some (component, _), Kind.first | some (_, component), _ => pure (some component)
            | none, _ => throw (.notAPair box.id "pair" pairType)
      return type.map ((box.id, port), ·)
    if found.isEmpty then pure known else typesOf grammar leaves design kinds fuel (known ++ found)

/-- The source port of the wire entering an input of a box. -/
@[expose] def wireSource (design : Design) (box : Design.Box) (port : String) :
    Except Refusal (String × String) :=
  match design.wires.find? (fun wire ↦ wire.to.box == box.id && wire.to.port == port) with
  | some wire => .ok (wire.from.box, wire.from.port)
  | none => .error (.design (.missingInput box.id port))

/-- Gives the compiled diagram of a design of signals, given the types of its leaves and its
inputs, or refuses with the reason. -/
def schedule (grammar : Grammar) (leaves : Leaves) (design : Design) : Except Refusal Schedule := do
  let kinds ← design.boxes.mapM fun box ↦ return (box.id, ← kindOf leaves box)
  -- Every wire leaves an output port and enters an input port of its boxes.
  for wire in design.wires do
    let some sourceKind := kinds.lookup wire.from.box
      | throw (.design (.unknownPort wire.from.box wire.from.port))
    unless sourceKind.outputs.contains wire.from.port do
      throw (.design (.unknownPort wire.from.box wire.from.port))
    let some targetKind := kinds.lookup wire.to.box
      | throw (.design (.unknownPort wire.to.box wire.to.port))
    unless targetKind.inputs.contains wire.to.port do
      throw (.design (.unknownPort wire.to.box wire.to.port))
  -- Every input port takes a wire.
  for (id, kind) in kinds do
    for port in kind.inputs do
      unless design.wires.any (fun wire ↦ wire.to.box == id && wire.to.port == port) do
        throw (.design (.missingInput id port))
  let inputs := design.boxes.filter fun box ↦ kinds.lookup box.id == some .input
  let outputs := design.boxes.filter fun box ↦ kinds.lookup box.id == some .output
  let delays := design.boxes.filter fun box ↦ kinds.lookup box.id == some .delay
  if inputs.isEmpty then throw (.design .noInput)
  if outputs.isEmpty then throw (.design .noOutput)
  -- The inputs and the delays are the sources of the signals, which every order places first.
  let (ordered, looped) := design.orderOf (inputs ++ delays)
  unless looped.isEmpty do throw (.design (.loopWithoutDelay (looped.map (·.id))))
  let types ← typesOf grammar leaves design kinds (design.boxes.length + 1) []
  let typeOf := fun (box : Design.Box) (port : String) ↦
    (match types.lookup (box.id, port) with
    | some type => pure type
    | none => throw (.design (.undeterminedType box.id port)) : Except Refusal Lean.Expr)
  let sourceOf := wireSource design
  for box in design.boxes do
    for port in ((kinds.lookup box.id).map Kind.outputs).getD [] do
      let _ ← typeOf box port
  let inputTypes ← inputs.mapM (typeOf · "signal")
  let delayTypes ← delays.mapM (typeOf · "output")
  -- The environment that the first leaf reads: the inputs, and the values of the delays.
  let some inputType := grammar.productOf inputTypes | throw (.design .noInput)
  let (environment, inputBase, delayBase) := match grammar.productOf delayTypes with
    | some loopType =>
      (Lean.mkApp2 grammar.product inputType loopType, Selection.first .whole,
        Selection.second .whole)
    | none => (inputType, .whole, .whole)
  let initial := (inputs.zip (Selection.componentsOf inputs.length inputBase)).map
      (fun (box, selection) ↦ ((box.id, "signal"), selection)) ++
    (delays.zip (Selection.componentsOf delays.length delayBase)).map
      fun (box, selection) ↦ ((box.id, "output"), selection)
  -- Every box in its order extends the selections of the environment, a leaf by a step that runs
  -- it beside the environment.
  -- The signals that the end reads: every output of the diagram, and the next value of every delay.
  let ending := (outputs.filterMap fun box ↦ (sourceOf box "signal").toOption) ++
    delays.filterMap fun box ↦ (sourceOf box "input").toOption
  let rest := ordered.drop (inputs.length + delays.length)
  let (environment, selections, steps) ← rest.zipIdx.foldlM
    (init := (environment, initial, ([] : List Term)))
    fun (environment, selections, steps) (box, index) ↦ do
      let selectionAt := fun (port : String) ↦ (do
        let source ← sourceOf box port
        match selections.lookup source with
        | some selection => pure selection
        | none => throw (.design (.undeterminedType box.id port)) : Except Refusal Selection)
      match kinds.lookup box.id with
      | some (.leaf leaf) | some (.operation leaf _) => do
        -- Every input port of the box with the type that it takes: the input of the machine of a
        -- leaf, and the operand of every port of an operation.
        let ports := match kinds.lookup box.id with
          | some (.operation _ ports) => ports
          | _ => [("input", leaf.input)]
        for (port, expected) in ports do
          let source ← sourceOf box port
          let some actual := types.lookup source
            | throw (Refusal.design (.undeterminedType box.id port))
          unless actual == expected do throw (.wireMismatch box.id port actual expected)
        let some selection := Selection.pairOf (← ports.mapM (selectionAt ·.1))
          | throw (Refusal.design (.missingInput box.id "input"))
        -- The signals that a box after this one or the end reads, which the environment keeps; the
        -- value of a constant box is no signal of it.
        let read := ((rest.drop (index + 1)).flatMap fun later ↦
            (((kinds.lookup later.id).map Kind.inputs).getD []).filterMap fun port ↦
              (sourceOf later port).toOption) ++ ending
        let constants := selections.filter (!·.2.readsArgument)
        let signals := selections.filter (·.2.readsArgument)
        let kept := signals.filter fun (port, _) ↦ read.contains port
        let keptTypes ← kept.mapM fun (port, _) ↦ match types.lookup port with
          | some type => pure type
          | none => throw (Refusal.design (.undeterminedType port.1 port.2))
        -- The environment drops the signals that nothing reads any more once they outnumber those
        -- it keeps, as a drop writes every signal it keeps anew, and passes on whole otherwise.
        if signals.length - kept.length ≤ kept.length then
          return (Lean.mkApp2 grammar.product environment leaf.output,
            ((box.id, "output"), Selection.second .whole) ::
              selections.map fun (port, selection) ↦
                (port, Selection.rebase (.first .whole) selection),
            steps ++ [Term.seriesOf (.ofFunction environment (.pair .whole selection))
              (.parallel (.identity environment) (.box box.id))])
        match grammar.productOf keptTypes, Selection.pairOf (kept.map (·.2)) with
        | some keptType, some keptSelection =>
          return (Lean.mkApp2 grammar.product keptType leaf.output,
            ((box.id, "output"), Selection.second .whole) ::
              (kept.zip (Selection.componentsOf kept.length .whole)).map
                (fun ((port, _), component) ↦ (port, Selection.rebase (.first .whole) component)) ++
              constants,
            steps ++ [Term.seriesOf (.ofFunction environment (.pair keptSelection selection))
              (.parallel (.identity keptType) (.box box.id))])
        | _, _ =>
          -- Nothing is kept beside the output of the box, which is then the whole environment.
          return (leaf.output, ((box.id, "output"), Selection.whole) :: constants,
            steps ++ [Term.seriesOf (.ofFunction environment selection) (.box box.id)])
      | some .constant =>
        return (environment, ((box.id, "output"), .constant box.id) :: selections, steps)
      | some .pair =>
        return (environment,
          ((box.id, "pair"), .pair (← selectionAt "first") (← selectionAt "second")) :: selections,
          steps)
      | some .first => return (environment,
          ((box.id, "value"), .first (← selectionAt "pair")) :: selections, steps)
      | some .second => return (environment,
          ((box.id, "value"), .second (← selectionAt "pair")) :: selections, steps)
      | _ => return (environment, selections, steps)
  let selectionOf := fun (box : Design.Box) (port : String) ↦ (do
    let source ← sourceOf box port
    match selections.lookup source with
    | some selection => pure selection
    | none => throw (.design (.undeterminedType box.id port)) : Except Refusal Selection)
  let some outputSelection := Selection.pairOf (← outputs.mapM (selectionOf · "signal"))
    | throw (.design .noOutput)
  let some outputType := grammar.productOf (← outputs.mapM fun box ↦ do
      let source ← sourceOf box "signal"
      match types.lookup source with
      | some type => pure type
      | none => throw (Refusal.design (.undeterminedType box.id "signal")))
    | throw (.design .noOutput)
  -- The last step gives the outputs, and the next values of the delays where it has delays.
  let delayStates := delays.map fun box ↦ State.delay box.id
  let (final, loops) := match Selection.pairOf (← delays.mapM (selectionOf · "input")),
      delayStates.getLast? with
    | some loopSelection, some last =>
      (Term.ofFunction environment (.pair outputSelection loopSelection),
        delayStates.dropLast.foldr State.pair last)
    | _, _ => (Term.ofFunction environment outputSelection, State.unit)
  return {
    steps, last := final, loops := if delays.isEmpty then none else some loops
    input := inputType
    output := outputType
    inputs := inputs.map (·.id)
    delays := delays.map (·.id) |>.zip delayTypes }

/-- Assembles a schedule into one machine, with the state matching its simplified term. -/
@[expose] def Schedule.assemble (plan : Schedule) : Compiled :=
  let body := plan.steps.foldr Term.seriesOf plan.last
  let term := if plan.loops.isSome then Term.feedback body else body
  { term, input := plan.input, output := plan.output, inputs := plan.inputs, delays := plan.delays,
    state := term.stateOf (plan.loops.getD .unit) }

/-- Compiles an accepted wiring diagram into its synchronous machine. -/
@[expose] def compile (grammar : Grammar) (leaves : Leaves) (design : Design) :
    Except Refusal Compiled :=
  Schedule.assemble <$> schedule grammar leaves design

/-- Gives the JSON of a selection, an object that names its case by {lit}`_tag`. -/
def Selection.toJson : Selection → Lean.Json
  | .whole => .mkObj [("_tag", "Whole")]
  | .first inner => .mkObj [("_tag", "First"), ("of", inner.toJson)]
  | .second inner => .mkObj [("_tag", "Second"), ("of", inner.toJson)]
  | .pair left right =>
    .mkObj [("_tag", "Pair"), ("first", left.toJson), ("second", right.toJson)]
  | .constant id => .mkObj [("_tag", "Constant"), ("id", id)]

/-- A type of the values of a signal, as a target writes it apart from Lean: a rational number, a
boolean, the one value, or the pair of the values of two types. -/
inductive ValueType where
  /-- The rational numbers. -/
  | rational
  /-- The booleans. -/
  | boolean
  /-- The type of one value. -/
  | unit
  /-- The pairs of the values of two types. -/
  | pair (first second : ValueType)
  deriving Repr, BEq, Inhabited

/-- Gives the JSON of a type of the values of a signal, an object that names its case by
{lit}`_tag`. -/
def ValueType.toJson : ValueType → Lean.Json
  | .rational => .mkObj [("_tag", "Rational")]
  | .boolean => .mkObj [("_tag", "Boolean")]
  | .unit => .mkObj [("_tag", "Unit")]
  | .pair first second =>
    .mkObj [("_tag", "Pair"), ("first", first.toJson), ("second", second.toJson)]

/-- Gives the type of the values of a signal that a closed type of Lean is, by the types of the
grammar, where it is one. -/
def Grammar.valueTypeOf? (grammar : Grammar) (type : Lean.Expr) : Option ValueType :=
  if type == grammar.rational then some .rational
  else if type == grammar.boolean then some .boolean
  else if type == grammar.unit then some .unit
  else match type with
    | .app (.app product first) second =>
      if product == grammar.product then
        return .pair (← grammar.valueTypeOf? first) (← grammar.valueTypeOf? second)
      else none
    | _ => none

/-- Gives every type that the identity machines and the functions of the plumbing of a term take,
each once. -/
def Term.types : Term → List Lean.Expr
  | .box _ => []
  | .identity type => [type]
  | .ofFunction domain _ => [domain]
  | .series first second | .parallel first second => (first.types ++ second.types).eraseDups
  | .feedback body => body.types

/-- Gives the type of the values of every type of the plumbing of a term, or the first type that is
no type of a signal. -/
def Grammar.valueTypesOf (grammar : Grammar) (term : Term) :
    Except Lean.Expr (List (Lean.Expr × ValueType)) :=
  term.types.mapM fun type ↦ match grammar.valueTypeOf? type with
    | some valueType => pure (type, valueType)
    | none => throw type

/-- Gives the JSON of a term, an object that names its case by {lit}`_tag`, which the editor runs by
the functions of Falkara Simulation, with the type of the values of every identity machine and the
domain of every function of the plumbing, given the types of the values of the types of the term. -/
def Term.toJson (valueTypes : List (Lean.Expr × ValueType)) : Term → Lean.Json
  | .box id => .mkObj [("_tag", "Box"), ("id", id)]
  | .identity type => .mkObj [("_tag", "Identity"), ("type", typeOf type)]
  | .ofFunction domain selection =>
    .mkObj [("_tag", "OfFunction"), ("domain", typeOf domain), ("selection", selection.toJson)]
  | .series first second => .mkObj [("_tag", "Series"), ("first", first.toJson valueTypes),
    ("second", second.toJson valueTypes)]
  | .parallel first second => .mkObj [("_tag", "Parallel"), ("first", first.toJson valueTypes),
    ("second", second.toJson valueTypes)]
  | .feedback body => .mkObj [("_tag", "Feedback"), ("body", body.toJson valueTypes)]
where
  /-- The JSON of the type of the values of a type, or none where the term gives it none. -/
  typeOf (type : Lean.Expr) : Lean.Json :=
    ((valueTypes.lookup type).map ValueType.toJson).getD .null

/-- Gives the JSON of a state, an object that names its case by {lit}`_tag`. -/
def State.toJson : State → Lean.Json
  | .unit => .mkObj [("_tag", "Unit")]
  | .box id => .mkObj [("_tag", "Box"), ("id", id)]
  | .delay id => .mkObj [("_tag", "Delay"), ("id", id)]
  | .pair first second =>
    .mkObj [("_tag", "Pair"), ("first", first.toJson), ("second", second.toJson)]

end Translator.Wiring
