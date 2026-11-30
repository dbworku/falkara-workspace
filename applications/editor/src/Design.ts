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

/** A schema of the design file: the boxes of an application and the wires between them, as the theory states it, which Lean is to elaborate later. No two boxes share an id, every wire joins boxes of the design, and no input port takes more than one wire, as `theory/Checker/Design/Read.lean` refuses such a file too, so that a design read from a file is one the editor could have made. */
export const Design = Theory.Design.pipe(
  Schema.check(
    Schema.makeFilter(
      (design) =>
        new Set(design.boxes.map((box) => box.id)).size === design.boxes.length || {
          path: ['boxes'],
          issue: 'Expected every box to have an id of its own, as a wire names its boxes by id',
        },
    ),
    Schema.makeFilter(
      (design) =>
        design.wires.every(
          (wire) =>
            design.boxes.some((box) => box.id === wire.from.box) &&
            design.boxes.some((box) => box.id === wire.to.box),
        ) || {
          path: ['wires'],
          issue: 'Expected every wire to join two boxes of the design',
        },
    ),
    Schema.makeFilter(
      (design) =>
        new Set(design.wires.map((wire) => JSON.stringify([wire.to.box, wire.to.port]))).size ===
          design.wires.length || {
          path: ['wires'],
          issue: 'Expected at most one wire into every input port, as an input takes one value',
        },
    ),
  ),
);

/** The design file: the boxes of an application and the wires between them. */
export type Design = typeof Design.Type;

/** A schema of the design file as the JSON text it is kept in, written indented by two spaces, a value to a line, so that a person reads it and a change to it shows line by line. */
export const DesignJson = Schema.fromJsonString(Design, { space: 2 });

/** The design a JSON text holds; or a failure with the reason when the text is not JSON or not a design. */
export const fromJson = Schema.decodeExit(DesignJson);

/** The JSON text of a design; or a failure with the reason when the design breaks what the schema checks. */
export const toJson = Schema.encodeExit(DesignJson);

/** Tells whether two designs give Lean the same terms to elaborate: the same boxes by id, primitive, parameters and values, in their order, and the same wires, wherever the boxes lie and whatever the person named them, as Lean reads no position and no name. */
export const isSameElaboration: Equivalence.Equivalence<Design> = Equivalence.mapInput(
  Schema.toEquivalence(
    Schema.Struct({
      boxes: Schema.Array(Theory.Box.mapFields(Struct.omit(['position', 'name']))),
      wires: Schema.Array(Theory.Wire),
    }),
  ),
  (design: Design) => ({
    boxes: design.boxes.map(Struct.omit(['position', 'name'])),
    wires: design.wires,
  }),
);

/** The design with nothing on the canvas, which every new design starts as. */
export const empty: Design = { boxes: [], wires: [] };

/** The design with a box placed on the canvas after the others. The id of the box is one no box of the design has. */
export const add =
  (box: Theory.Box) =>
  (design: Design): Design => ({ boxes: [...design.boxes, box], wires: design.wires });

/** The design with the box of an id moved to a position. */
export const move =
  (id: string, position: Theory.Position) =>
  (design: Design): Design => ({
    boxes: design.boxes.map((box) => (box.id === id ? { ...box, position } : box)),
    wires: design.wires,
  });

/** The design without the box of an id and without every wire that left or entered it, as a wire joins two boxes of the design. */
export const remove =
  (id: string) =>
  (design: Design): Design => ({
    boxes: design.boxes.filter((box) => box.id !== id),
    wires: design.wires.filter((wire) => wire.from.box !== id && wire.to.box !== id),
  });

/** The design with a wire drawn, in place of any wire that entered the same input port, as an input takes one value. */
export const connect =
  (wire: Theory.Wire) =>
  (design: Design): Design => ({
    boxes: design.boxes,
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
  (design: Design): Design => ({
    boxes: design.boxes,
    wires: design.wires.filter((wire) => wire.to.box !== to.box || wire.to.port !== to.port),
  });

/** The design with the box of an id named, or with its name taken away where the name is empty, so that it goes by the title of its primitive and its number again. */
export const rename =
  (id: string, name: string) =>
  (design: Design): Design => ({
    boxes: design.boxes.map((box) =>
      box.id !== id
        ? box
        : name.trim() === ''
          ? Struct.omit(box, ['name'])
          : { ...box, name: name.trim() },
    ),
    wires: design.wires,
  });

/** The design with a parameter of the box of an id written anew. */
export const setParameter =
  (id: string, name: string, value: string) =>
  (design: Design): Design => ({
    boxes: design.boxes.map((box) =>
      box.id === id ? { ...box, parameters: { ...box.parameters, [name]: value } } : box,
    ),
    wires: design.wires,
  });

/** The design with the value of a parameter of the box of an id given anew. */
export const setValue =
  (id: string, name: string, value: Value.Value) =>
  (design: Design): Design => ({
    boxes: design.boxes.map((box) =>
      box.id === id ? { ...box, values: { ...box.values, [name]: value } } : box,
    ),
    wires: design.wires,
  });
