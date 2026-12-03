/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Export.Program

meta import Mathlib.Init -- shake: keep

/-!
# Main

The module defines the program {lit}`checker`, which checks diagrams of signals against an image
with the kernel of Lean alone, natively and as WebAssembly in a Worker of Cloudflare. It takes
commands one after another, each a word and a file:

- {lit}`init <image>` loads the image, replaying every constant through the kernel of Lean, holds
  it, and prints {lit}`{"image": <identity>, "constants": <count>}`, or prints
  {lit}`{"refused": <reason>}` and exits with {lit}`1` where the kernel refuses the image;
- {lit}`check <diagram>` checks a diagram of signals, such as {lit}`Accumulator.wiring.json`,
  against the image held, and prints its diagnostics, a refusal of the diagram a value of them, as
  the program {lit}`design` writes them, without the texts of Lean and Effect, which only the
  program {lit}`design` gives;
- {lit}`program <diagram>` gives the program of a diagram of signals and its test, checked against
  the image held, and prints {lit}`{"program": <text>, "test": <text>}`, the texts that the program
  {lit}`design` writes to {lit}`<Name>.wiring.ts` and {lit}`<Name>.wiring.test.ts`, or the
  diagnostics of the diagram with the refusals where it gives none.

## Implementation Notes

The program holds the image between its commands and between the calls of its main in one process,
in a reference that its module initializes, so that a WebAssembly instance that keeps its memory
between calls, as Emscripten keeps it without {lit}`EXIT_RUNTIME`, loads the image once and checks
every diagram after against it. The name of a diagram is the name of its file before its extensions.
-/

/-- The image that the program holds between its commands and between the calls of its main. -/
initialize heldImage : IO.Ref (Option Translator.Image) ← IO.mkRef none

/-- Runs the commands one after another, or exits with {lit}`1` where the kernel refuses an image,
and with {lit}`2` where a command is unknown, its file cannot be read, or a check finds no image
held. -/
def runCommands : List String → IO UInt32
  | [] => return 0
  | "init" :: path :: rest => do
    match ← (IO.FS.readBinFile path).toBaseIO with
    | .error error =>
      IO.eprintln s!"The image `{path}` cannot be read: {error}"
      return 2
    | .ok bytes =>
      match ← Translator.Image.load bytes with
      | .error reason =>
        IO.println (Lean.Json.mkObj [("refused", reason)]).compress
        return 1
      | .ok image =>
        heldImage.set (some image)
        IO.println (Lean.Json.mkObj [("image", image.identity),
          ("constants", image.environment.constants.toList.length)]).compress
        runCommands rest
  | "check" :: path :: rest => do
    let some image ← heldImage.get
      | IO.eprintln "No image is held: `init <image>` loads one."
        return 2
    match ← (IO.FS.readFile path).toBaseIO with
    | .error error =>
      IO.eprintln s!"The diagram `{path}` cannot be read: {error}"
      return 2
    | .ok text =>
      let name := (((System.FilePath.mk path).fileName.getD path).splitOn ".").headD path
      IO.print (image.check name text).render
      runCommands rest
  | "program" :: path :: rest => do
    let some image ← heldImage.get
      | IO.eprintln "No image is held: `init <image>` loads one."
        return 2
    match ← (IO.FS.readFile path).toBaseIO with
    | .error error =>
      IO.eprintln s!"The diagram `{path}` cannot be read: {error}"
      return 2
    | .ok text =>
      let name := (((System.FilePath.mk path).fileName.getD path).splitOn ".").headD path
      match ← Translator.Export.programOf image name text with
      | .ok (program, test) =>
        IO.println (Lean.Json.mkObj [("program", program), ("test", test)]).compress
      | .error refusals =>
        IO.print ({ design := name, refusals, types := [], terms := [] } :
          Translator.Design.Diagnostics).render
      runCommands rest
  | _ => do
    IO.eprintln "The checker takes `init <image>`, `check <diagram>`, and `program <diagram>`, one \
      after another."
    return 2

/-- Runs the checker on its commands. -/
public def main (arguments : List String) : IO UInt32 :=
  runCommands arguments
