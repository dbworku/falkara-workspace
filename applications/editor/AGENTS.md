# Falkara Workspace Editor

The notes of the editor, beside the workspace `AGENTS.md`. `EFFECT-UI.md` logs every limitation of Effect UI met here.

## Color Schemes

**Every view is developed and checked in the light and the dark scheme alike.**

- Every color is a pair in `Environment.ts`, its light and its dark value, which StyleX receives as their `light-dark()`. Every color of text set on a background is a pair of `pairs` there, verified with `Color.verify` in both schemes as the build works out the values, and every border, dot of the grid, handle, wire and state drawn on a background is a pair of `boundaries`, held to the 3:1 of WCAG 2.2 Non-text Contrast. A dark scheme lifts each level of background by making it lighter than the one under it: the ground, then the panels, then what is raised on them.
- StyleX writes `light-dark()` as it is, lowering nothing (`vite.config.ts`). Lowered, it becomes variables that only a lowered `color-scheme` defines, which `src/Styles.css` is not in development, and every color goes blank.
- The scheme is the `data-scheme` of the root, which `src/Scheme.ts` sets and keeps under `schemeKey`, and the inline script of `index.html` reads under the same key before the first paint, so that the prerendered document never shows the other scheme first.
- A view is done when it has been looked at, and its tests pass, in both schemes.

## Palette

**The translator writes the palette from the theory, and no other file of the editor names a primitive, but `src/Glyph.ts` for its glyph.**

- `src/Palette.theory.ts` holds every primitive that the palette offers, each with the type that the theory gives every port and every parameter, the text of its definition in Lean, and the signature of its counterpart in Effect. The file is never edited by hand: the translator overwrites it whenever it runs, so a change starts in the theory.
- `lake exe translator palette Simulation Falkara.Simulation.Coalgebra.MealyMachine ../applications/editor/src/Palette.theory.ts` in `theory` writes the file again after `lake build`, and `vp fmt applications/editor/src/Palette.theory.ts` in the root of the repository formats it.
- `src/Palette.ts` holds the schemas of a type, a port, and a primitive, which `vp check` holds the written file to, and re-exports the primitives.
- The palette groups the primitives by `Palette.categoryOf`, which reads the category from the types of the ports alone: a run where an output is a stream, else a machine, a transformation or a composition by whether it takes no input, one, or more. The groups lie in one quiet list on the panel, set apart by space and a small label alone; the first group holds the primitives the person pinned, and is shown only while it holds one, and a pinned primitive keeps its row in its category too.
- Every primitive has a glyph of its own in `src/Glyph.ts`, which draws what it does, so that no two rows look alike; it is the one module that names primitives, and a primitive with no glyph there, as from a later theory, takes the glyph of its category. The glyph is on its row and on the header of every box of it, in the ink of its category on its tint. Each category has three colors of a hue of its own in `Environment.ts`, verified in both schemes like every other color; `src/Category.stylex.ts` carries them, set by a row and a box, and the palette shows the hue in its glyphs alone.
- A row is one target, at least 32 pixels high. Its card, a short while after the pointer rests on it or the keyboard's focus comes to it, lies beside the palette, anchored to the row by CSS anchor positioning (`EFFECT-UI.md` entry 45), and says what the primitive makes and its ports; it takes no pointer and covers no row. The pin of a row is a target of 28 pixels with the title Pin or Unpin, in outline while the pointer is over the row, filled and always shown once pinned.
- A click on a row, or Enter, places a box in the middle of the view, by the size of the canvas panel that a Subscription follows (`EFFECT-UI.md` entry 44), down the diagonal until no box lies exactly there; the box is selected and highlighted as it appears. A drag starts only after the pointer goes `Geometry.dragThreshold` from the press, and is dragged by pointer events, not by a native drag (`EFFECT-UI.md` entry 42): the box follows the pointer over the canvas, which shows a ring while it takes the drop, and is placed where the pointer is released, drawn to the grid by `Geometry.attract`, as a box moved by its header is. Released off the canvas, or given up by Escape, it places nothing.
- The search matches the titles of primitives and of categories and marks the part it matches. `/` anywhere but in a field, and Command-K or Control-K anywhere, go to it; the arrow down goes from it into the list, Enter in it places the first primitive it shows, and Escape clears it and gives focus to the canvas.
- The list is one stop of the order of focus, its items the groups and the rows: the arrows up and down, Home and End move between them, the arrow left and right close and open a group, a letter goes to the next row whose title starts with it, and P pins or unpins the primitive of a row.
- The palette is as wide as its edge is dragged or moved by the arrow keys, between `Geometry.paletteWidths`, and folds to a rail of glyphs by its button or by Command-B or Control-B, where the card names each glyph.

## History

**Every change of the design is one step that undo goes back over and redo goes forward over, by Command-Z, Shift-Command-Z, or their Control keys.**

- `recorded` in `src/Editor.ts` keeps the design before a change in `history`, a hundred at most. A change of the same kind right after another joins it: a parameter written letter by letter, a box moved key by key. A drag is one step as it ends, an insert by a click, a drop or Enter is one, and opening a design file is one.
- The history is not kept for the next visit: a session restored starts with none.

## Session

**Everything a person makes or sets outlasts a reload of the page: the design with every parameter written in the inspector, the view of the canvas, the closed groups, the pins, the width and the fold of the palette, and the color scheme.**

- `src/Session.ts` reads the session the browser keeps under `falkara-editor/session` as a component of its own, as the switch of the color scheme reads its choice, so that no test of the editor resolves the reading (`EFFECT-UI.md` entry 38), and tells the editor, which takes it up unless a box was placed before the browser answered.
- The editor keeps the session by a Subscription keyed on its JSON text: every change starts the keeping anew, and the browser keeps the session once it has rested for `keepDelay`, so that a drag is kept once rather than at every move. A Story or a Scene runs no Subscription, so no test of the editor resolves the keeping.
- What a person does for a moment is not kept: the selection, a wire being drawn, a drag, the search, the history, the last check and the last refusal. A session kept before a field was added to it reads that field as it starts, so that no session is lost to a newer editor.

## Wires

**A wire never runs over a box, nor under one: it goes around every box.**

- `Geometry.wireRoute` routes every wire, the one being drawn too, in straight runs along rows and columns: out of its output to the right and into its input from the left by a step of the grid, and between them a clearance of half a step from every box, the boxes of its own ports included. It takes the route shortest by length and by the cost of its turns, down the middle of a gap between boxes, and `Geometry.wirePath` rounds its turns.
- A box laid over an end of a wire, which the wire cannot keep clear of, is the one box it does not go around.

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

**The button Check has the translator check the design with Lean, the button Run checks it and runs the program that the translator writes, and the editor shows what Lean refuses and what the program gives until the design changes.**

- The Command `CheckDesign` in `src/Editor.ts` posts the design file to `/design/check`, or to `/design/run` for a run, and decodes the answer by the schema `Answer` of `src/Diagnostics.ts`: the diagnostics of the mode `design` of the translator, and for a run the first elements of every stream of the program. A test provides `CheckDesign.layerTest`, which answers every design with the diagnostics and the outputs that the test gives it.
- `CheckDesignVite.ts` serves both paths in the development server alone: it writes the design file into a directory of its own, runs `lake exe translator design Simulation <file> <directory>` in `theory`, and answers with the diagnostics that the translator writes there. A run writes into a directory in `libraries/simulation`, so that the program imports the package by its name, loads the program into the server, which Node.js runs with its types stripped, and takes the first ten elements of every box whose `binding` in the diagnostics is a stream, written as Lean writes a value. The build serves nothing, so the deployed editor checks and runs no design.
- Both paths take a design only as `application/json`, which a page of another site sends only with the consent of the server, as the elaboration of the texts of a design in Lean can run code.
- An agent never starts the development server. The person who develops the editor starts it and checks the path through `CheckDesignVite.ts`, which the tests leave out.
- A box that Lean refuses is edged in the danger and described by what Lean says of it, a wire into an input that Lean refuses is drawn in the danger, and the inspector says every refusal of the selected box beside the port or the parameter that the refusal names. The danger is a pair of `pairs` and of `boundaries` in `Environment.ts`.
- The designs in `designs/` are the fixtures that the checks of the translator in `theory/TranslatorTest` read, and `src/Design.test.ts` reads `designs/Twice.design.json` by the schema of a design of the editor.

## Inspection

**The inspector of a box shows in the section Lean the texts of the theory, never a text that the editor writes itself.**

- The section always shows the definition of the primitive in Lean and the signature of its counterpart in Effect, from the palette.
- After a check of the design as it stands, the section shows as well the term of the box that the kernel of Lean checked and the expression of Effect that the translator writes for it, from the `terms` of the diagnostics.
- After a run of the design as it stands, the section of a box that is a stream shows as well the first elements that its expression gave, from the `outputs` of the answer.
