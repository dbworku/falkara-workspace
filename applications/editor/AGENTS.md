# Falkara Workspace Editor

The notes of the editor, beside the workspace `AGENTS.md`. `EFFECT-UI.md` logs every limitation of Effect UI met here.

## Color Schemes

**Every view is developed and checked in the light and the dark scheme alike.**

- Every color is a pair in `Environment.ts`, its light and its dark value, which StyleX receives as their `light-dark()`. Every color of text set on a background is a pair of `pairs` there, verified with `Color.verify` in both schemes as the build works out the values, and every border, dot of the grid, handle, wire and state drawn on a background is a pair of `boundaries`, held to the 3:1 of WCAG 2.2 Non-text Contrast. A dark scheme lifts each level of background by making it lighter than the one under it: the ground, then the panels, then what is raised on them.
- StyleX writes `light-dark()` as it is, lowering nothing (`vite.config.ts`). Lowered, it becomes variables that only a lowered `color-scheme` defines, which `src/Styles.css` is not in development, and every color goes blank.
- The scheme is the `data-scheme` of the root, which `src/Scheme.ts` sets and keeps under `schemeKey`, and the inline script of `index.html` reads under the same key before the first paint, so that the prerendered document never shows the other scheme first.
- A view is done when it has been looked at, and its tests pass, in both schemes.

## Palette

**The translator writes the palette from the theory, and no other file of the editor names a primitive.**

- `src/Palette.theory.ts` holds every primitive that the palette offers, each with the type that the theory gives every port and every parameter, the text of its definition in Lean, and the signature of its counterpart in Effect. The file is never edited by hand: the translator overwrites it whenever it runs, so a change starts in the theory.
- `lake exe translator palette Simulation Falkara.Simulation.Coalgebra.MealyMachine ../applications/editor/src/Palette.theory.ts` in `theory` writes the file again after `lake build`, and `vp fmt applications/editor/src/Palette.theory.ts` in the root of the repository formats it.
- `src/Palette.ts` holds the schemas of a type, a port, and a primitive, which `vp check` holds the written file to, and re-exports the primitives.

## Typing

**A wire is drawn only where the types of the design with the wire unify, and Lean alone judges a design.**

- `src/Typing.ts` renames the type parameters of every box by the id of the box and unifies the types of the wires in the order of the design. Every port shows its type after the substitution of the wires, and a wire whose types do not unify stays out of the design and is said on the status bar and in the inspector.
- The unifier serves the drawing alone. A design that it accepts and Lean refuses is refused.

## Design File

**The editor opens only a design file that holds a design it could have made, and the design replaces the one on the canvas whole.**

- The button Open in the section Design file of the inspector opens the picker of the browser, and the Command `OpenDesign` in `src/Editor.ts` reads the file chosen, decodes it by the schema of `src/Design.ts`, and solves its wires by `src/Typing.ts`. A file that cannot be read, holds no design, or holds a wire whose types do not unify leaves the design on the canvas as it is, and the inspector says why.
- An opened design comes with nothing the person was doing before, no selection, no refusal, no check, and the view at the origin, so that the boxes stand where the file places them. A box placed next is numbered after the highest number that the file gives a box.
- The status beside Open and Copy says the last of them, and the designs in `designs/` are files that Open takes.

## Checking

**The button Check has the translator check the design with Lean, and the editor shows what Lean refuses until the design changes.**

- The Command `CheckDesign` in `src/Editor.ts` posts the design file to `/design/check` and decodes the diagnostics of the mode `design` of the translator by the schema of `src/Diagnostics.ts`. A test provides `CheckDesign.layerTest`, which answers every design with the diagnostics that the test gives it.
- `CheckDesignVite.ts` serves `/design/check` in the development server alone: it writes the design file into a directory of its own, runs `lake exe translator design Simulation <file> <directory>` in `theory`, and answers with the diagnostics that the translator writes there. The build serves nothing, so the deployed editor checks no design.
- An agent never starts the development server. The person who develops the editor starts it and checks the path through `CheckDesignVite.ts`, which the tests leave out.
- A box that Lean refuses is edged in the danger and described by what Lean says of it, a wire into an input that Lean refuses is drawn in the danger, and the inspector says every refusal of the selected box beside the port or the parameter that the refusal names. The danger is a pair of `pairs` and of `boundaries` in `Environment.ts`.
- The designs in `designs/` are the fixtures that the checks of the translator in `theory/TranslatorTest` read, and `src/Design.test.ts` reads `designs/Twice.design.json` by the schema of a design of the editor.

## Inspection

**The inspector of a box shows in the section Lean the texts of the theory, never a text that the editor writes itself.**

- The section always shows the definition of the primitive in Lean and the signature of its counterpart in Effect, from the palette.
- After a check of the design as it stands, the section shows as well the term of the box that the kernel of Lean checked and the expression of Effect that the translator writes for it, from the `terms` of the diagnostics.
