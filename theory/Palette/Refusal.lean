/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Message

/-!
# Refusal

The module defines the refusals of the palette, a failure for every declaration of the theory that
has no primitive in the palette, for rules of the translator that give no grammar of the wiring of
machines, and for a call of the program {lit}`palette` with other arguments than it takes, each
with the message that it renders.

## Implementation Notes

A refusal is data, which renders its message only where it is reported, as a refusal of the
translator does, so the message of every reason stands in one place.
-/

public section

namespace Translator

/-- A reason why the palette takes no primitive of a declaration, or the program {lit}`palette`
writes no palette. -/
inductive PaletteRefusal where
  /-- A declaration has no primitive in the palette, as the palette has no type for a type of its
  ports or its parameters. -/
  | paletteType (name : Lean.Name) (type : String)
  /-- A declaration has no primitive in the palette, as a type parameter occurs in the type of no
  port and no parameter, so no wire determines it. -/
  | undeterminedImplicit (name : Lean.Name) (parameter : String)
  /-- A declaration has no primitive in the palette, as Lean holds no range of its source. -/
  | noDefinition (name : Lean.Name)
  /-- The rules of the translator give no grammar of the wiring of machines, which the image of the
  checker holds. -/
  | noGrammar
  /-- The program takes other arguments than the directory of a theory, the file of the palette,
  the file of the image, and modules of the theory. -/
  | arguments

/-- Gives the message of a refusal of the palette. -/
def PaletteRefusal.render : PaletteRefusal → Lean.MessageData
  | .paletteType name type => m!"`{name}` has no primitive in the palette, as the palette has no \
      type for {type}."
  | .undeterminedImplicit name parameter => m!"`{name}` has no primitive in the palette, as its \
      type parameter `{parameter}` occurs in the type of no port and no parameter, so no wire \
      determines it."
  | .noDefinition name => m!"`{name}` has no primitive in the palette, as Lean holds no range of \
      its source."
  | .noGrammar => m!"The rules of the translator give no grammar of the wiring of machines."
  | .arguments => m!"The palette takes the directory of the theory of a package, such as \
      `Simulation`, the file of TypeScript to write the palette of the editor into, the file to \
      write the image of the checker into, and the modules of the theory whose declarations the \
      palette offers, such as `Falkara.Simulation.Coalgebra.MealyMachine`."

end Translator
