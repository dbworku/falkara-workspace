import { Equivalence, Schema, Struct } from 'effect';

import * as Theory from '#src/Design.theory';
import type * as Value from '#src/Value';

/**
 * A schema of a place on the canvas, from its origin, in CSS pixels.
 *
 * The theory states the design file once, in `theory/Design/Schema.lean`, and the program `design` writes its schemas into `Design.theory.ts`, `lake exe design schemas ../applications/editor/src` from `theory`, so that the editor reads and writes the file Lean reads and no other.
 */
export { Position } from '#src/Design.theory';

/** A schema of a port of a box, as the theory states it: the box by its id, and the port by the name the primitive of the box gives it. */
export { Port } from '#src/Design.theory';

/** A schema of a box, as the theory states it: a primitive of the theory placed on the canvas, with the name the person gave it and its position, which Lean reads and keeps none of. */
export { Box } from '#src/Design.theory';

/** A schema of a wire, as the theory states it: the composition of two boxes, from an output port of one to an input port of the other. */
export { Wire } from '#src/Design.theory';

/** A schema of the package of npm that the program of a design ships as, its name and how it ships, one of `packageKinds`, as the theory states it, which Lean reads and keeps none of. */
export { Package, packageKinds } from '#src/Design.theory';

/** The longest name that npm takes for a package, its scope included. */
const packageNameLength = 214;

/**
 * Tells whether a text is a name that npm takes for a new package: at most 214 characters, in
 * lowercase, of letters, digits, `-`, `.`, `_` and `~`, not opening with `.` or `_`, under a scope
 * `@scope/` where it has one.
 *
 * @param name The text to tell of.
 */
export const isPackageName = (name: string): boolean =>
  name.length <= packageNameLength &&
  /^(?:@[a-z0-9-~][a-z0-9-._~]*\/)?[a-z0-9-~][a-z0-9-._~]*$/.test(name);

/**
 * Gives the name of a package that a design file suggests, its name without its extensions in
 * lowercase, every run of what npm takes in no name a `-`, or `design` where nothing of it is left.
 *
 * @param file The name of the design file, or none for a design never opened or saved.
 */
export const packageNameOf = (file: string | null): string => {
  const suggested = (file ?? '')
    .replace(/\..*$/, '')
    .toLowerCase()
    .replace(/[^a-z0-9-._~]+/g, '-')
    .replace(/^[-._]+|[-.]+$/g, '');
  return isPackageName(suggested) && suggested !== '' ? suggested : 'design';
};

/** A schema of the design file: the boxes of an application and the wires between them, as the theory states it, which Lean is to elaborate later, with its type. No two boxes share an id, every wire joins boxes of the design, and no input port takes more than one wire, the invariants of a design that `theory/Checker/Design/Read.lean` states once and refuses a file by, and the program `design` writes as the checks of the schema with the same messages, so that a design read from a file is one the editor could have made. */
export { Design } from '#src/Design.theory';

/** A schema of the design file as the JSON text it is kept in, written indented by two spaces, a value to a line, so that a person reads it and a change to it shows line by line. */
export const DesignJson = Schema.fromJsonString(Theory.Design, { space: 2 });

/** The design a JSON text holds; or a failure with the reason when the text is not JSON or not a design. */
export const fromJson = Schema.decodeExit(DesignJson);

/** The JSON text of a design; or a failure with the reason when the design breaks what the schema checks. */
export const toJson = Schema.encodeExit(DesignJson);

/** Tells whether two designs give Lean the same terms to elaborate: the same boxes by id, primitive, parameters and values, in their order, and the same wires, wherever the boxes lie and whatever the person named them, as Lean reads no position and no name. */
export const isSameElaboration: Equivalence.Equivalence<Theory.Design> = Equivalence.mapInput(
  Schema.toEquivalence(
    Schema.Struct({
      boxes: Schema.Array(Theory.Box.mapFields(Struct.omit(['position', 'name']))),
      wires: Schema.Array(Theory.Wire),
    }),
  ),
  (design: Theory.Design) => ({
    boxes: design.boxes.map(Struct.omit(['position', 'name'])),
    wires: design.wires,
  }),
);

/** The design with nothing on the canvas, which every new design starts as. */
export const empty: Theory.Design = { boxes: [], wires: [] };

/** The design with a box placed on the canvas after the others. The id of the box is one no box of the design has. */
export const add =
  (box: Theory.Box) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    boxes: [...design.boxes, box],
  });

/** The design with the box of an id moved to a position. */
export const move =
  (id: string, position: Theory.Position) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    boxes: design.boxes.map((box) => (box.id === id ? { ...box, position } : box)),
  });

/** The design without the box of an id and without every wire that left or entered it, as a wire joins two boxes of the design. */
export const remove =
  (id: string) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    boxes: design.boxes.filter((box) => box.id !== id),
    wires: design.wires.filter((wire) => wire.from.box !== id && wire.to.box !== id),
  });

/** The design with a wire drawn, in place of any wire that entered the same input port, as an input takes one value. */
export const connect =
  (wire: Theory.Wire) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    wires: [
      ...design.wires.filter(
        (drawn) => drawn.to.box !== wire.to.box || drawn.to.port !== wire.to.port,
      ),
      wire,
    ],
  });

/** The design without the wire that enters an input port, which names the wire, as no input port takes two. */
export const disconnect =
  (to: Theory.Port) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    wires: design.wires.filter((wire) => wire.to.box !== to.box || wire.to.port !== to.port),
  });

/** The design with the box of an id named, or with its name taken away where the name is empty, so that it goes by the title of its primitive and its number again. */
export const rename =
  (id: string, name: string) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    boxes: design.boxes.map((box) =>
      box.id !== id
        ? box
        : name.trim() === ''
          ? Struct.omit(box, ['name'])
          : { ...box, name: name.trim() },
    ),
  });

/** The design with a parameter of the box of an id written anew. */
export const setParameter =
  (id: string, name: string, value: string) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    boxes: design.boxes.map((box) =>
      box.id === id ? { ...box, parameters: { ...box.parameters, [name]: value } } : box,
    ),
  });

/** The design with the value of a parameter of the box of an id given anew. */
export const setValue =
  (id: string, name: string, value: Value.Value) =>
  (design: Theory.Design): Theory.Design => ({
    ...design,
    boxes: design.boxes.map((box) =>
      box.id === id ? { ...box, values: { ...box.values, [name]: value } } : box,
    ),
  });

/**
 * The design with its package of npm chosen, or with none where none is given.
 *
 * @param chosen The name and the kind of the package, or none.
 */
export const setPackage =
  (chosen: Theory.Package | null) =>
  (design: Theory.Design): Theory.Design =>
    chosen === null ? Struct.omit(design, ['package']) : { ...design, package: chosen };
