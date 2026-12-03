module

meta import Design.Program

/-!
# Program

The module defines the checks of the names that the program of a design binds the terms of its
boxes to: the id of a box gives its name in camel case where the name is an identifier of
TypeScript and no reserved word.

## Implementation Notes

The checks compare the names with the text that they print by {lit}`#guard_msgs` on {lit}`#eval`,
as {lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

/-- info: [(some box1), (some theCounter), (some box), none, none, none] -/
#guard_msgs in
#eval show IO Unit from do
  IO.println (["box-1", "the-counter", "box", "1-box", "box 1", "new"].map
    Translator.Effect.bindingNameOf?)
