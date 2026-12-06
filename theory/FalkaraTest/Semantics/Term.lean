module

public import Semantics.Term

/-!
# Term

The module defines the checks of the meaning of the terms of the core at the forms that no function
of the theory takes: the pairs and the patterns that take them apart, an element of a pair, the one
value of the type of one value, the sums, the options, a list, an application, a call, a binding,
and a choice by a decided proposition and by the literals of a match on a natural number, each a
theorem that the term means the value of Lean that it stands for, which the kernel of Lean closes by
definition, a choice at every value of its variables, a term that means nothing at a type it does
not have, a pair whose names differ from those of its product, and the integer of a rational
literal, which means nothing outside the literal.

## Implementation Notes

The terms name no declaration of the theory, so they mean what they mean under the interpretation
that interprets none, whose every structure and type parameter stands for the empty type and whose
monad is the identity monad.
-/

public section

namespace Translator.Core.Term

/-- The interpretation that interprets no declaration of the theory, whose every structure and
type parameter stands for the empty type and whose monad is the identity monad. -/
abbrev uninterpreted : Interpretation :=
  ⟨⟨fun _ ↦ PEmpty, fun _ ↦ PEmpty, Id⟩, inferInstanceAs (Monad Id), [], [], []⟩

/-- A function that takes a pair apart by a pattern and swaps its components means the swap of
Lean, $`(a, b) \mapsto (b, a)`. -/
theorem denote_pairPattern :
    denote uninterpreted []
        (.lambda [⟨.pair none (.name "a") (.name "b"), none⟩]
          (.pair none (.bound "b") (.bound "a")))
        (.unary (.product none .rational .boolean) (.product none .boolean .rational)) =
      some fun _ (pair : Rat × Bool) ↦ (pair.2, pair.1) :=
  rfl

/-- The first element of a pair means the first projection of Lean, $`(a, b) \mapsto a`. -/
theorem denote_element :
    denote uninterpreted [] (.lambda [⟨.name "pair", none⟩] (.element (.bound "pair") 0))
        (.unary (.product none .string .character) .string) =
      some fun _ (pair : String × Char) ↦ pair.1 :=
  rfl

/-- A function that takes the one value of the type of one value means the constant function of
Lean, $`() \mapsto 1`. -/
theorem denote_unitPattern :
    denote uninterpreted [] (.lambda [⟨.unit, none⟩] (.number 1))
        (.unary .unit .natural) =
      some fun _ (_ : Unit) ↦ (1 : ℕ) :=
  rfl

/-- A sum whose right summand a function negates means the map of the sums of Mathlib, and the
right summand of a sum the right summand of Lean, $`s \mapsto (-\cdot) <\$> s` and
$`s \mapsto \mathrm{getRight?}(s)`. -/
theorem denote_sumMap_sumGetRight :
    denote uninterpreted []
        (.lambda [⟨.name "sum", none⟩] (.primitive .sumMap
          [.lambda [⟨.name "x", none⟩] (.primitive .rationalNegate [.bound "x"]), .bound "sum"]))
        (.unary (.sum .boolean .rational) (.sum .boolean .rational)) =
      some (fun _ (sum : Bool ⊕ Rat) ↦ (fun x ↦ -x) <$> sum) ∧
    denote uninterpreted []
        (.lambda [⟨.name "sum", none⟩] (.primitive .sumGetRight [.bound "sum"]))
        (.unary (.sum .boolean .rational) (.option .rational)) =
      some fun _ (sum : Bool ⊕ Rat) ↦ sum.getRight? :=
  ⟨rfl, rfl⟩

/-- The left summand of a sum means the left injection of Lean, $`b \mapsto \mathrm{inl}(b)`. -/
theorem denote_sumLeft :
    denote uninterpreted []
        (.lambda [⟨.name "b", none⟩] (.primitive .sumLeft [.bound "b"]))
        (.unary .boolean (.sum .boolean .natural)) =
      some fun _ (b : Bool) ↦ (Sum.inl b : Bool ⊕ ℕ) :=
  rfl

/-- The value of an option that a function squares, with the default 0, means the value of the map
of the options of Lean, $`o \mapsto \mathrm{getD}(\mathrm{map}(x \mapsto x x, o), 0)`. -/
theorem denote_option :
    denote uninterpreted []
        (.lambda [⟨.name "option", none⟩] (.primitive .optionGetD
          [.primitive .optionMap [.lambda [⟨.name "x", none⟩]
            (.primitive .rationalMultiply [.bound "x", .bound "x"]), .bound "option"],
          .primitive .rationalLiteral [.natural 0]]))
        (.unary (.option .rational) .rational) =
      some fun _ (option : Option Rat) ↦ (option.map fun x ↦ x * x).getD ((0 : ℕ) : Rat) :=
  rfl

/-- The option that holds no value means the empty option of Lean, $`\mathrm{none}`. -/
theorem denote_optionNone :
    denote uninterpreted [] (.primitive .optionNone []) (.option .character) =
      some fun _ ↦ (none : Option Char) :=
  rfl

/-- A list of strings means the list of Lean, $`[a, b]`. -/
theorem denote_array :
    denote uninterpreted [] (.array [.text "a", .text "b"]) (.array .string) =
      some fun _ ↦ ["a", "b"] :=
  rfl

/-- A function that a binding names, applied to an argument, and a function of two parameters
called with both means the value of Lean that they give, $`(x \mapsto -x)(1)` and
$`(x, y \mapsto x - y)(1, 1)`. -/
theorem denote_bindApplyCall :
    denote uninterpreted []
        (.bind "negate"
          (.lambda [⟨.name "x", some .rational⟩] (.primitive .rationalNegate [.bound "x"]))
          (.call (.bound "negate") [.primitive .rationalLiteral [.natural 1]]))
        .rational =
      some (fun _ ↦ -((1 : ℕ) : Rat)) ∧
    denote uninterpreted
        [("subtract", .binary .rational .rational .rational)]
        (.call (.bound "subtract") [.primitive .rationalLiteral [.natural 1],
          .primitive .rationalLiteral [.natural 1]])
        .rational =
      some fun values ↦ values.1 ((1 : ℕ) : Rat) ((1 : ℕ) : Rat) :=
  ⟨rfl, rfl⟩

/-- A positional function of several parameters means the function of Lean taking its arguments,
rejects mismatched arity, and passes a named binary callback to {name}`Primitive.optionMap₂`. -/
theorem denote_positional :
    denote uninterpreted []
        (.lambda [⟨.name "x", none⟩, ⟨.name "y", none⟩]
          (.primitive .rationalAdd [.bound "x", .bound "y"]))
        (.binary .rational .rational .rational) =
      some (fun _ (x y : Rat) ↦ x + y) ∧
    denote uninterpreted []
        (.lambda [⟨.name "a", none⟩, ⟨.name "b", none⟩, ⟨.name "c", none⟩]
          (.primitive .booleanCond [.bound "a", .bound "b", .bound "c"]))
        (.function (.ofList [.boolean, .natural, .natural]) .natural) =
      some (fun _ (a : Bool) (b c : ℕ) ↦ cond a b c) ∧
    denote uninterpreted
        [("curried", .unary .rational (.unary .rational .rational))]
        (.call (.bound "curried") [.primitive .rationalLiteral [.natural 1],
          .primitive .rationalLiteral [.natural 1]])
        .rational = none ∧
    denote uninterpreted
        [("subtract", .binary .rational .rational .rational)]
        (.call (.bound "subtract") [.primitive .rationalLiteral [.natural 1]])
        (.unary .rational .rational) = none ∧
    denote uninterpreted
        [("combine", .binary .rational .rational .rational),
          ("left", .option .rational), ("right", .option .rational)]
        (.primitive .optionMap₂ [.bound "combine", .bound "left", .bound "right"])
        (.option .rational) =
      some fun values ↦ Option.map₂ values.1 values.2.1 values.2.2.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A string means nothing at the booleans, as it is no boolean. -/
theorem denote_text_boolean : denote uninterpreted [] (.text "a") .boolean = none :=
  rfl

/-- A pair of named fields means its components at a product of the same names, and nothing at a
product without names, as a target writes the one as an object and the other as a tuple. -/
theorem denote_namedPair :
    denote uninterpreted [] (.pair (some ("x", "y")) (.number 1) (.text "a"))
        (.product (some ("x", "y")) .natural .string) = some (fun _ ↦ ((1 : ℕ), "a")) ∧
    denote uninterpreted [] (.pair (some ("x", "y")) (.number 1) (.text "a"))
        (.product none .natural .string) = none :=
  ⟨rfl, rfl⟩

/-- The integer of a rational literal means nothing outside the literal, not even at the natural
numbers, and the literal takes no natural number of the type of the natural numbers, as Effect
writes the integer as an integer of arbitrary size and a natural number as a number. -/
theorem denote_natural :
    denote uninterpreted [] (.natural 5) .natural = none ∧
    denote uninterpreted [] (.primitive .rationalLiteral [.number 5]) .rational =
      none :=
  ⟨rfl, rfl⟩

/-- A choice by whether a natural number is less than another between their two differences means
the choice of Lean by the proposition, $`a, b \mapsto \mathrm{ite}(a < b, b - a, a - b)`. -/
theorem denote_choiceByProposition :
    denote uninterpreted []
        (.lambda [⟨.name "a", none⟩, ⟨.name "b", none⟩]
          (.primitive .booleanCond [.primitive .naturalLessThan [.bound "a", .bound "b"],
            .primitive .naturalSub [.bound "b", .bound "a"],
            .primitive .naturalSub [.bound "a", .bound "b"]]))
        (.binary .natural .natural .natural) =
      some fun _ (a b : ℕ) ↦ if a < b then b - a else a - b :=
  congrArg some (funext fun _ ↦ funext fun (a : ℕ) ↦ funext fun (b : ℕ) ↦
    Bool.cond_decide (a < b) _ _)

/-- A choice by the equality of a natural number to 0 and then to 1 means the match of Lean on the
number by the literals 0 and 1 and a pattern that takes every other number,
$`n \mapsto 7` at $`0`, $`8` at $`1`, and $`n + 1` elsewhere. -/
theorem denote_choiceByLiterals :
    denote uninterpreted []
        (.lambda [⟨.name "n", none⟩]
          (.primitive .booleanCond [.primitive .naturalEquals [.bound "n", .number 0], .number 7,
            .primitive .booleanCond [.primitive .naturalEquals [.bound "n", .number 1], .number 8,
              .primitive .naturalAdd [.bound "n", .number 1]]]))
        (.unary .natural .natural) =
      some fun _ (n : ℕ) ↦
        (match n with
          | 0 => 7
          | 1 => 8
          | other => other + 1 : ℕ) :=
  congrArg some (funext fun _ ↦ funext fun n ↦ by rcases n with _ | _ | n <;> rfl)

end Translator.Core.Term
