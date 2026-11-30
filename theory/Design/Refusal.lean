/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Message

/-!
# Refusal

The module defines the refusals of the program `design` that are no refusal of a design: a call of
the program with other arguments than it takes, with the message that it renders. A refusal of a
design is a value of its diagnostics, `DesignRefusal` of `Checker/Refusal`, which the program writes
rather than fails with.

## Implementation Notes

A refusal is data, which renders its message only where it is reported, as a refusal of the
translator does.
-/

public section

namespace Translator

/-- A reason why the program `design` writes nothing. -/
inductive CheckRefusal where
  /-- The program takes other arguments than the directory of a theory, a design file or a diagram
  of signals, and a directory, or the word `schemas` and a directory. -/
  | arguments

/-- Gives the message of a refusal of the program `design`. -/
def CheckRefusal.render : CheckRefusal → Lean.MessageData
  | .arguments => m!"The program `design` takes the directory of the theory of a package, such as \
      `Simulation`, a design file, `<Name>.design.json`, or a diagram of signals, \
      `<Name>.wiring.json`, and the directory to write its diagnostics and its program into, or \
      `schemas` and the directory of the source of the editor to write the schemas of a design \
      file and of its diagnostics into."

end Translator
