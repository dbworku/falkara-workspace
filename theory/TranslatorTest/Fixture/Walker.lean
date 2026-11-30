module

public import TranslatorTest.Fixture.Coordinate

import Binding.Effect.ExportTypeScript

/-!
# Walker

The module defines the declarations with type parameters that the checks of the translator write: a
step, which reaches a state and leaves a trace, the move that gives a step from a state upon an
input, a walker that takes a move, and the state a walker reaches. The module defines as well a
course, a structure without type parameters whose field is a function and names the coordinate of
another module of the theory.
-/

@[expose] public section

namespace Geometry

/-- A step of a walk, the state it reaches and the trace it leaves. -/
structure Step (State Trace : Type) where
  /-- The state the step reaches. -/
  state : State
  /-- The trace the step leaves. -/
  trace : Trace

export_typescript Step
  r"A step of a walk, the state it reaches and the trace it leaves."
  (state
    r"The state the step reaches.")
  (trace
    r"The trace the step leaves.")
  constructor
    r"Creates a step from the state it reaches and the trace it leaves."

/-- A function that gives the step from a state upon an input. -/
abbrev Step.Move (State Input Trace : Type) : Type :=
  (currentState : State) → (input : Input) → Step State Trace

export_typescript Step.Move
  r"A function that gives the step from a state upon an input."

/-- A walker that takes a step upon every input. -/
structure Walker (State Input Trace : Type) where
  /-- The function that gives the step of the walker from a state upon an input. -/
  move : Step.Move State Input Trace

export_typescript Walker
  r"A walker that takes a step upon every input."
  (move
    r"The function that gives the step of the walker from a state upon an input.")
  constructor
    r"Creates a walker from the function that gives its step."

/-- Gives the state a walker reaches from a state upon an input. -/
def Walker.next {State Input Trace : Type} (walker : Walker State Input Trace) (state : State)
    (input : Input) : State :=
  (walker.move state input).state

export_typescript Walker.next
  r"Gives the state a walker reaches from a state upon an input."

/-- A course that turns every coordinate into another. -/
structure Course where
  /-- The function that gives the coordinate the course turns a coordinate into. -/
  turn : (coordinate : Coordinate) → Coordinate

export_typescript Course
  r"A course that turns every coordinate into another."
  (turn
    r"The function that gives the coordinate the course turns a coordinate into.")
  constructor
    r"Creates a course from the function that turns a coordinate."

end Geometry
