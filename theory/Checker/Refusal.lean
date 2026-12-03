/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Std.Data.DTreeMap.Internal.Operations

meta import Mathlib.Init -- shake: keep

/-!
# Refusal

The module defines the refusals of a design of the editor, each with the box, the port, and the
parameter that it names and its message, and the list of the names of every way that a design is
refused, which the palette of the editor takes as the kinds of a refusal.

## Implementation Notes

A refusal of a design holds every term and type as text, printed where the check meets it, as its
message leaves the program in the diagnostics of the design, where no context of Lean prints it.

The list of the kinds is checked against the refusals by {lit}`DesignRefusal.kind_mem_kinds`, so
a new way of refusing a design reaches the palette of the editor with the build that adds it.

The module takes Mathlib by a {lit}`meta import` alone, for its linters as Lean compiles the
module, so that the checker, which links the module, links neither Mathlib nor the elaborator of
Lean.
-/

public section

namespace Translator

/-- A reason why Lean refuses a design of the editor, which names the box, the port, and the
parameter that it concerns by the names of the design and every term and type as Lean prints them
where it meets them. -/
inductive DesignRefusal where
  /-- The file is no design. -/
  | designJson (reason : String)
  /-- A box names a primitive that the theory has no primitive of. -/
  | unknownPrimitive (box primitive : String)
  /-- A wire names a port that the primitive of its box lacks. -/
  | unknownPort (box port : String)
  /-- An input port of a box takes no wire. -/
  | missingInput (box port : String)
  /-- A parameter of a box has no text. -/
  | missingParameter (box parameter : String)
  /-- The wires lead around a cycle. -/
  | cyclicDesign (boxes : List String)
  /-- The text of a parameter of a box is no term of Lean. -/
  | parameterSyntax (box parameter message : String)
  /-- The text of a parameter of a box does not elaborate at the type that its wires fix. -/
  | parameterType (box parameter expected message : String)
  /-- A wire into an input port of a box carries a type that the port does not take. -/
  | wireMismatch (box port actual expected : String)
  /-- A type of the term of a box stays open, as neither its wires nor its parameters fix it. -/
  | undeterminedType (box term : String)
  /-- The kernel of Lean refuses the term of a box. -/
  | kernelRefusal (box message : String)
  /-- The term of a box has no program, for the reason that the program {lit}`design` gives. -/
  | untranslatable (box message : String)
  /-- The constructor of a bundled structure has no box, as a field of the structure is no function
  of nested parameters into a pair. -/
  | designConstructor (box field : String)
  /-- The wires of a diagram of signals lead around a cycle through no delay. -/
  | loopWithoutDelay (boxes : List String)
  /-- A box of a diagram of signals takes a component of a value at a port of a type that is no
  product. -/
  | notAPair (box port type : String)
  /-- A diagram of signals has no input. -/
  | noInput
  /-- A diagram of signals has no output. -/
  | noOutput
  /-- A parameter of a box is a text of Lean, which the checker, holding no elaborator, cannot
  read. -/
  | elaborationUnavailable (box parameter : String)
  deriving Repr, BEq

/-- Gives the name of the way that a refusal of a design refuses, the name of its constructor. -/
def DesignRefusal.kind : DesignRefusal → String
  | .designJson .. => "designJson"
  | .unknownPrimitive .. => "unknownPrimitive"
  | .unknownPort .. => "unknownPort"
  | .missingInput .. => "missingInput"
  | .missingParameter .. => "missingParameter"
  | .cyclicDesign .. => "cyclicDesign"
  | .parameterSyntax .. => "parameterSyntax"
  | .parameterType .. => "parameterType"
  | .wireMismatch .. => "wireMismatch"
  | .undeterminedType .. => "undeterminedType"
  | .kernelRefusal .. => "kernelRefusal"
  | .untranslatable .. => "untranslatable"
  | .designConstructor .. => "designConstructor"
  | .loopWithoutDelay .. => "loopWithoutDelay"
  | .notAPair .. => "notAPair"
  | .noInput => "noInput"
  | .noOutput => "noOutput"
  | .elaborationUnavailable .. => "elaborationUnavailable"

/-- The names of every way that a design is refused, in the order of the constructors. -/
def DesignRefusal.kinds : List String :=
  ["designJson", "unknownPrimitive", "unknownPort", "missingInput", "missingParameter",
    "cyclicDesign", "parameterSyntax", "parameterType", "wireMismatch", "undeterminedType",
    "kernelRefusal", "untranslatable", "designConstructor", "loopWithoutDelay", "notAPair",
    "noInput", "noOutput", "elaborationUnavailable"]

/-- The list of the kinds names the kind of every refusal of a design. -/
theorem DesignRefusal.kind_mem_kinds (refusal : DesignRefusal) :
    refusal.kind ∈ DesignRefusal.kinds := by
  cases refusal <;> simp [DesignRefusal.kind, DesignRefusal.kinds]

/-- Gives the box that a refusal of a design names, where it names one. -/
def DesignRefusal.box? : DesignRefusal → Option String
  | .designJson _ | .cyclicDesign _ | .loopWithoutDelay _ | .noInput | .noOutput => none
  | .unknownPrimitive box _ | .unknownPort box _ | .missingInput box _ | .missingParameter box _
  | .parameterSyntax box .. | .parameterType box .. | .wireMismatch box .. | .undeterminedType box _
  | .kernelRefusal box _ | .untranslatable box _ | .designConstructor box _ | .notAPair box ..
  | .elaborationUnavailable box _ => some box

/-- Gives the port that a refusal of a design names, the input port where it names a wire into it,
where it names one. -/
def DesignRefusal.port? : DesignRefusal → Option String
  | .unknownPort _ port | .missingInput _ port | .wireMismatch _ port .. | .notAPair _ port _ =>
    some port
  | _ => none

/-- Gives the parameter that a refusal of a design names, where it names one. -/
def DesignRefusal.parameter? : DesignRefusal → Option String
  | .missingParameter _ parameter | .parameterSyntax _ parameter _
  | .parameterType _ parameter .. | .elaborationUnavailable _ parameter => some parameter
  | _ => none

/-- Gives the message of a refusal of a design. -/
def DesignRefusal.render : DesignRefusal → String
  | .designJson reason => s!"The file is no design: {reason}"
  | .unknownPrimitive box primitive => s!"The primitive `{primitive}` of `{box}` is no primitive \
      of the theory."
  | .unknownPort box port => s!"`{box}` has no port `{port}`."
  | .missingInput box port => s!"The input `{port}` of `{box}` takes no wire."
  | .missingParameter box parameter => s!"The parameter `{parameter}` of `{box}` has no text."
  | .cyclicDesign boxes => s!"The wires lead around a cycle among \
      {", ".intercalate (boxes.map (s!"`{·}`"))}, so none of them has a term."
  | .parameterSyntax box parameter message => s!"The text of `{parameter}` of `{box}` is no term \
      of Lean: {message}"
  | .parameterType box parameter expected message => s!"The text of `{parameter}` of `{box}` does \
      not elaborate at `{expected}`: {message}"
  | .wireMismatch box port actual expected => s!"The wire into `{port}` of `{box}` carries \
      `{actual}`, and the port takes `{expected}`."
  | .undeterminedType box term => s!"A type of `{box}` stays open, as neither its wires nor its \
      parameters fix it: `{term}`"
  | .kernelRefusal box message => s!"The kernel of Lean refuses the term of `{box}`: {message}"
  | .untranslatable box message => s!"The term of `{box}` has no program: {message}"
  | .designConstructor box field => s!"`{box}` has no term, as its field `{field}` is no function \
      of nested parameters into a pair, which the parameter of a box gives."
  | .loopWithoutDelay boxes => s!"The wires lead around a loop without a delay among \
      {", ".intercalate (boxes.map (s!"`{·}`"))}, so none of them has a value at a step before the \
      others."
  | .notAPair box port type => s!"`{box}` takes a component of the value at `{port}`, whose type \
      `{type}` is no product."
  | .noInput => "The diagram has no input, so it gives no machine of its signals."
  | .noOutput => "The diagram has no output, so it gives no machine of its signals."
  | .elaborationUnavailable box parameter => s!"The parameter `{parameter}` of `{box}` is a text \
      of Lean, which only the program `design` elaborates; the checker takes a value."

end Translator
