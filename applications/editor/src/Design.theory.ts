// Written by the translator from `Translator.Schema.design`, so every change by hand is lost when the translator runs.
import { Schema } from 'effect';

import * as Value from '#src/Value';

/** A place on the canvas, from its origin, which has no edge, so that a place left of or above the origin is negative, measured in CSS pixels. Lean takes a position of every box and keeps none. */
export const Position = Schema.Struct({
  /** The distance right of the origin, negative to its left. */
  x: Schema.Finite,
  /** The distance below the origin, negative above it. */
  y: Schema.Finite,
});

/** A place on the canvas, from its origin, which has no edge, so that a place left of or above the origin is negative, measured in CSS pixels. Lean takes a position of every box and keeps none. */
export type Position = typeof Position.Type;

/** A port of a box: the box by its id, and the port by the name that the primitive of the box gives it. */
export const Port = Schema.Struct({
  /** The id of the box that the port is on. */
  box: Schema.String,
  /** The name of the port among the inputs or the outputs of the primitive of the box. */
  port: Schema.String,
});

/** A port of a box: the box by its id, and the port by the name that the primitive of the box gives it. */
export type Port = typeof Port.Type;

/** A box: a primitive of the theory placed in a design. */
export const Box = Schema.Struct({
  /** The name that the box goes by in the design, which no other box of the design shares. */
  id: Schema.String,
  /** The name of the primitive that the box is, as the palette lists it. */
  primitive: Schema.String,
  /** The name that the person gave the box, which the canvas and the inspector show in place of the title of its primitive and its number, none while the person gave it none. Lean reads no name, as it names a box by its id. */
  name: Schema.optionalKey(Schema.String),
  /** Where the top left corner of the box lies on the canvas. */
  position: Position,
  /** The text of every parameter of the box as it is written in Lean, by the name of the parameter. A text that is not blank is what Lean elaborates in place of the value of the parameter, which only the program `design` does. */
  parameters: Schema.Record(Schema.String, Schema.String),
  /** The value of every parameter of the box that takes one in place of a text, written in the fields of its type rather than in Lean, by the name of the parameter, none while no parameter of the box was given a value. */
  values: Schema.optionalKey(Schema.Record(Schema.String, Value.Value)),
});

/** A box: a primitive of the theory placed in a design. */
export type Box = typeof Box.Type;

/** A wire, from an output port of a box to an input port of another. */
export const Wire = Schema.Struct({
  /** The output port that the wire leaves. */
  from: Port,
  /** The input port that the wire enters. */
  to: Port,
});

/** A wire, from an output port of a box to an input port of another. */
export type Wire = typeof Wire.Type;

/** A design: the boxes of an application and the wires between them, which the name of its file names. */
export const Design = Schema.Struct({
  /** The boxes, in the order that the design places them. */
  boxes: Schema.Array(Box),
  /** The wires, in the order that the design draws them. */
  wires: Schema.Array(Wire),
});

/** A design: the boxes of an application and the wires between them, which the name of its file names. */
export type Design = typeof Design.Type;
