module

meta import Core.Term.Simplification

/-!
# Term

The module defines the checks of the terms of the core and their simplification: a pair with the
names of its fields and a tuple of the same components are two terms, a primitive keeps its
arguments in order, and simplification reduces atomic and dead bindings, projections across
choices, single-use beta reductions (refusing duplicate binder names), identical choices, whole
record bindings, and inlined helper calls.

## Implementation Notes

The checks compare the terms with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

open Translator.Core

/--
info: Translator.Core.Term.primitive
  (Translator.Core.Primitive.streamCons)
  [Translator.Core.Term.element (Translator.Core.Term.sample "keys") 0, Translator.Core.Term.bound "rest"]
-/
#guard_msgs in
#eval Term.primitive .streamCons [.element (.sample "keys") 0, .bound "rest"]

/-- info: false -/
#guard_msgs in
#eval Term.pair (some ("tone", "next")) (.bound "x") (.bound "y") ==
  Term.pair none (.bound "x") (.bound "y")

/-- info: [true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval
  let box : Reference := { declaration := `Fixture.Box, module := `Fixture, words := ["Box"] }
  let helper : Reference := { declaration := `Fixture.get, module := `Fixture, words := ["get"] }
  let inline : Reference → Option (List String × Term) := fun ref ↦
    if ref = helper then some (["b"], .field (.bound "b") "a") else none
  let condRecord := Term.primitive .booleanCond
    [.bound "flag",
      .construct box none [("a", .bound "x"), ("b", .bound "y")],
      .construct box none [("a", .bound "z"), ("b", .bound "w")]]
  [(Term.bind "x" (.number 1) (.bound "x")).simplified (fun _ ↦ none) 4 == .number 1,
    (Term.bind "dead" (.call (.bound "f") [.bound "a"]) (.number 2)).simplified (fun _ ↦ none) 4 ==
      .number 2,
    (Term.field condRecord "a").simplified (fun _ ↦ none) 4 ==
      .primitive .booleanCond [.bound "flag", .bound "x", .bound "z"],
    (Term.call (.lambda [⟨.name "a", none⟩] (.primitive .naturalAdd [.bound "a", .number 2]))
        [.bound "v"]).simplified (fun _ ↦ none) 4 ==
      .primitive .naturalAdd [.bound "v", .number 2],
    (Term.call (.lambda [⟨.name "x", none⟩, ⟨.name "x", none⟩] (.bound "x"))
        [.number 1, .number 2]).simplified (fun _ ↦ none) 4 ==
      .call (.lambda [⟨.name "x", none⟩, ⟨.name "x", none⟩] (.bound "x")) [.number 1, .number 2],
    (Term.primitive .booleanCond [.bound "flag", .bound "x", .bound "x"]).simplified
        (fun _ ↦ none) 4 == .bound "x",
    (Term.bind "p" (.call (.bound "f") [.bound "a"])
        (.primitive .naturalAdd [.element (.bound "p") 0, .element (.bound "p") 1])).simplified
        (fun _ ↦ none) 4 ==
      .bind "p" (.call (.bound "f") [.bound "a"])
        (.primitive .naturalAdd [.element (.bound "p") 0, .element (.bound "p") 1]),
    (Term.global helper [.construct box none [("a", .bound "v")]]).simplified inline 4 ==
      .bound "v"]


/-- info: [true, true, true] -/
#guard_msgs in
#eval
  let lit := Term.number
  let args := [lit 2, lit 8, lit 3, lit 0,
    .lambda [⟨.name "s", none⟩, ⟨.name "i", none⟩] (.primitive .naturalAdd [.bound "s", .bound "i"])]
  let loop := Term.primitive .forRangeFold args
  let f : Reference := { declaration := `Fixture.flag, module := `Fixture, words := ["flag"] }
  let functions := fun ref ↦ if ref == f then some (["flag", "lanes"],
    Term.primitive .booleanCond [.bound "flag", .primitive .naturalEquals [.bound "lanes", lit 8],
      .primitive .booleanFalse []]) else none
  [loop.simplified functions 4 == .primitive .naturalAdd [.primitive .naturalAdd [lit 0, lit 2], lit 5],
    (Term.global f [.primitive .booleanTrue [], lit 8]).simplified functions 4 == .primitive .booleanTrue [],
    (Term.primitive .forRangeFold (args.set 1 (.bound "stop"))).simplified functions 4 ==
      .primitive .forRangeFold (args.set 1 (.bound "stop"))]
