module

meta import Translator.Lean.Design

/-!
# Design

The module defines the checks of the names that the elaboration gives the boxes of a design: the id
of a box gives its name in camel case where the name is an identifier of TypeScript and no reserved
word.

## Implementation Notes

The checks compare the names with the text that they print by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

/-- info: [(some box1), (some theCounter), (some box), none, none, none] -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.println (["box-1", "the-counter", "box", "1-box", "box 1", "new"].map
    Translator.Lean.Design.nameOf?)
