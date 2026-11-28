/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Core.Term

/-!
# Design

The module defines a design of the editor in the core: a binding of the term of every box to a
name, in an order where every box follows the boxes wired into it, and the values that the kernel
of Lean computes for the first elements of every box whose term is a stream, which a target checks
its program against.

## Implementation Notes

The term of a box names every box wired into it by the name of its binding, as a target binds the
term of every box once and a wire passes the value of the binding.
-/

public section

namespace Translator.Core

/-- A binding of the term of a box of a design to a name. -/
structure Design.Binding where
  /-- The id of the box in the design. -/
  box : String
  /-- The name that the term binds to, which the term of every box wired from it names. -/
  name : String
  /-- The term of the box. -/
  term : Term
  deriving Repr, BEq

/-- A check of the term of a box of a design whose term is a stream: the values that the kernel of
Lean computes for its first elements. -/
structure Design.Check where
  /-- The id of the box in the design. -/
  box : String
  /-- The name of the binding of the box. -/
  name : String
  /-- The values that the kernel of Lean computes for the first elements of the stream. -/
  values : List Value
  deriving Repr, BEq

/-- A design in the core: the bindings of its boxes and the checks of its streams. -/
structure Design where
  /-- The name of the design. -/
  name : String
  /-- The bindings of the boxes, each after the boxes wired into it. -/
  bindings : List Design.Binding
  /-- The checks of the boxes whose terms are streams, in the order of their bindings. -/
  checks : List Design.Check
  deriving Repr, BEq

end Translator.Core
