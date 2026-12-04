import { Option } from 'effect';

import type * as Design from '#src/Design';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';

/** A box of a thumbnail: where it lies and how large it is on the canvas, the category whose tint fills it, where its ports lie, and whether it is an input of the design, where the design starts, or an output, where the result comes out. */
export interface ThumbnailBox {
  readonly bounds: Geometry.Bounds;
  readonly category: Palette.Category;
  readonly ports: ReadonlyArray<Design.Position>;
  readonly input: boolean;
  readonly output: boolean;
}

/** The thumbnail of a design: its boxes and the paths of its wires as the canvas draws them, in the pixels of the canvas, and the view box that holds them tightly, which the view scales to fit its area, its proportions kept. */
export interface Thumbnail {
  readonly boxes: ReadonlyArray<ThumbnailBox>;
  readonly wires: ReadonlyArray<string>;
  readonly viewBox: {
    readonly x: number;
    readonly y: number;
    readonly width: number;
    readonly height: number;
  };
}

/** The margin around the bounds of a thumbnail, in the pixels of the canvas: the half of a line that lies outside them. */
const edge = 2;

/**
 * The thumbnail of a design, drawn from the design itself: every box at its place and of the height its ports give it on the canvas, by the primitive the palette gives it in a diagram of signals, and every wire on the route `Geometry.wireRoute` gives it around the boxes, from the anchor of its output to that of its input, so that the thumbnail shows what opens. The view box holds them all, with no padding of its own, as the area the view draws it in gives the padding.
 *
 * @param design The design to draw.
 */
export const thumbnailOf = (design: Design.Design): Thumbnail => {
  const placed = design.boxes.map((box) => ({
    box,
    primitive: Palette.ofBox(false, design.boxes, box.primitive),
  }));
  const portsOf = (primitive: Option.Option<Palette.Primitive>) =>
    Option.match(primitive, {
      onNone: () => ({ inputs: [], outputs: [] }),
      onSome: ({ inputs, outputs }) => ({ inputs, outputs }),
    });
  const boxes = placed.map(({ box, primitive }) => {
    const { inputs, outputs } = portsOf(primitive);
    return {
      bounds: {
        x: box.position.x,
        y: box.position.y,
        width: Geometry.boxWidth,
        height: Geometry.boxHeight(Math.max(inputs.length, outputs.length)),
      },
      category: Option.match(primitive, {
        onNone: (): Palette.Category => 'machines',
        onSome: Palette.categoryOf,
      }),
      ports: [
        ...inputs.map((_, index) => Geometry.inputAnchor(box.position, index)),
        ...outputs.map((_, index) => Geometry.outputAnchor(box.position, index)),
      ],
      input: box.primitive === 'Wiring.input',
      output: box.primitive === 'Wiring.output',
    };
  });
  const obstacles = boxes.map(({ bounds }) => bounds);
  const routes = design.wires.flatMap((wire) => {
    const from = placed.find(({ box }) => box.id === wire.from.box);
    const to = placed.find(({ box }) => box.id === wire.to.box);
    if (from === undefined || to === undefined) return [];
    return [
      Geometry.wireRoute(
        Geometry.outputAnchor(
          from.box.position,
          Math.max(
            portsOf(from.primitive).outputs.findIndex((port) => port.name === wire.from.port),
            0,
          ),
        ),
        Geometry.inputAnchor(
          to.box.position,
          Math.max(
            portsOf(to.primitive).inputs.findIndex((port) => port.name === wire.to.port),
            0,
          ),
        ),
        obstacles,
      ),
    ];
  });
  const points = [
    ...obstacles.flatMap(({ x, y, width, height }) => [
      { x, y },
      { x: x + width, y: y + height },
    ]),
    ...routes.flat(),
  ];
  if (points.length === 0)
    return { boxes, wires: [], viewBox: { x: 0, y: 0, width: 16, height: 10 } };
  const left = Math.min(...points.map(({ x }) => x));
  const right = Math.max(...points.map(({ x }) => x));
  const top = Math.min(...points.map(({ y }) => y));
  const bottom = Math.max(...points.map(({ y }) => y));
  return {
    boxes,
    wires: routes.map(Geometry.wirePath),
    // The bounds with a margin of the edge a line takes, so that no line is cut.
    viewBox: {
      x: left - edge,
      y: top - edge,
      width: right - left + edge * 2,
      height: bottom - top + edge * 2,
    },
  };
};
