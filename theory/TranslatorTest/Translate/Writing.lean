module

meta import Translator.Translate

/-!
# Writing

The module defines the checks of the writing of the files of a program of the theory: a header
names the translator, the palette program, or the design program, as a comment of TypeScript or of
Markdown, and a text without one is written by hand; a run refuses a path that it writes and that
holds a file by hand, and a file that the program wrote and that the run writes no longer, a stale
file, while it writes over a file of its own, leaves a file by hand and a file of another program
that it does not write as they are, and writes a path that holds no file.

## Implementation Notes

The checks compare the refusals with their expected values by {lit}`#guard_msgs` on {lit}`#eval`,
as {lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

/--
info: [some "the translator", some "the palette program", some "the design program", none, none]
-/
#guard_msgs in
#eval ["// Written by the translator from `Falkara.Simulation`, so every change by hand is lost.",
  "// Written by the palette program from `Falkara.Simulation.Coalgebra.MealyMachine`.",
  "<!-- Written by the design program from the design `Twice`. -->",
  "// Written by hand from `Falkara.Simulation`.",
  "export const written = 'Written by the translator from';"].map Translator.writerOf?

/--
info: ["`src/Stale.ts` is written by the translator, as its first line is its header, and the run writes it no longer, so the translator writes nothing until the file is deleted.",
  "`src/Hand.ts` is written by hand, as its first line is no header of the translator, of the palette program, or of the design program, so the program leaves it as it is and writes nothing."]
-/
#guard_msgs in
#eval show Lean.MetaM (List String) from
  (Translator.writingRefusalsOf "the translator" [
      (.mk "src/Kept.ts", "// Written by the translator from `Kept`."),
      (.mk "src/Stale.ts", "// Written by the translator from `Stale`."),
      (.mk "src/Color.ts", "export const color = 'pink';"),
      (.mk "src/Hand.ts", "export const hand = 'written';"),
      (.mk "src/Palette.theory.ts", "// Written by the palette program from `Palette`.")]
    [.mk "src/Kept.ts", .mk "src/Hand.ts", .mk "src/New.ts"]).mapM (·.render.toString)
