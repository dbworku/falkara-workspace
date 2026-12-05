import * as Space from '@falkara/presentation/Space';
import { Rational } from 'effect';

import type { Position } from '#src/Design';

// The geometry of the canvas, in CSS pixels of the canvas, as the design file measures positions. The canvas has no edge: a box lies anywhere, at negative positions too, and the grid runs on without end. The view sizes every box from these values and the wires are drawn from them, so that a wire meets its ports without any element being measured. Every length of a box is a whole count of steps of the grid, so that a box placed on the grid has its edges and the ends of its wires on lines of the grid too.

/** The step of the square grid every box is placed on: the step of the space scale of Falkara Presentation whose factor of body text is one, the spacing unit over the share of body text it is, as the editor keeps body text at the default font size. A cell of the grid is then one em of the text in a box, and every length of the canvas is a count of the unit the panels are spaced by. */
export const gridStep = Rational.toNumberUnsafe(
  // The factor of the spacing unit is a positive constant, so the division never divides by zero.
  Rational.divideUnsafe(Space.spacingUnit, Space.spacingUnitFactor),
);

/** The closest the dots of the grid are drawn to one another on the screen: the spacing unit of Falkara Presentation, half a step of the grid. Zoomed out further, the view draws the dot of every second line of the grid, or of every fourth and so on, so that the grid stays a grid rather than a haze, every dot still where lines of the grid cross. */
export const minimumDotSpacing = Rational.toNumberUnsafe(Space.spacingUnit);

/**
 * How far apart the dots of the grid lie on the screen at a zoom: a step of the grid at the zoom, times the fewest doublings, none at most zooms, that keep them at `minimumDotSpacing` or farther, so that every dot drawn lies where lines of the grid cross.
 *
 * @param zoom The zoom of the view.
 */
export const dotSpacingOf = (zoom: number): number =>
  gridStep * zoom * 2 ** Math.max(Math.ceil(Math.log2(minimumDotSpacing / (gridStep * zoom))), 0);

/** The width of a box, thirteen steps of the grid, which fits the longest title of the palette and a port name on either side. */
export const boxWidth = gridStep * 13;

/** The height of the header of a box, which holds its title and is the handle it is dragged by: two steps of the grid, the fewest whole steps that hold a line of body text, one and a half steps at the line height of the type scale. Above the 24 CSS pixels WCAG 2.2 Target Size (Minimum) requires of a target. */
export const headerHeight = gridStep * 2;

/** The height of the row of a port: two steps of the grid, the fewest whole steps that hold a line of text and that are even, so that the middle of the row, where the wires of the port end, lies on a line of the grid. Above the 24 CSS pixels WCAG 2.2 Target Size (Minimum) requires of a target. */
export const portHeight = gridStep * 2;

/** The diameter of the handle of a port, the dot on the edge of a box where the wires of the port end: large enough to read as a place to press, while the whole row of the port is the target. */
export const handleSize = 14;

/** The side of the target of a handle, the square around its dot that a pointer presses, out over the edge of the box too: the 24 CSS pixels WCAG 2.2 Target Size (Minimum) requires of a target, whatever size the dot is drawn at. */
export const portTarget = 24;

/** Where the first box is placed from the top left corner of the view, two steps of the grid clear of its edges. */
export const firstBoxOffset = gridStep * 2;

/** How far each new box is placed from the one before, down and to the right: the height of a header, so that the header of the box before stays in view. */
export const nextBoxOffset = headerHeight;

/** How many new boxes are placed down and to the right before the next starts over at the first place, so that new boxes stay in view. */
export const nextBoxCount = 8;

/** The position on the grid nearest to a position, where every box is placed, dropped, dragged and moved to, on either side of the origin. Adding zero turns the negative zero that rounding gives just left of or above the origin into zero, so that the design file reads 0 and two positions at the origin are equal. */
export const snap = (position: Position): Position => ({
  x: Math.round(position.x / gridStep) * gridStep + 0,
  y: Math.round(position.y / gridStep) * gridStep + 0,
});

/** The widths the edge of the palette is dragged between, and the width it starts at, in CSS pixels: no narrower than a box, thirteen steps of the grid, so that every title a box holds fits a row beside its glyph, and no wider than twice that, so that the canvas keeps the room; it starts at sixteen steps. */
export const paletteWidths = {
  minimum: gridStep * 13,
  initial: gridStep * 16,
  maximum: gridStep * 26,
};

/** The width of the rail the palette folds to: four steps of the grid, a glyph and the room around it. */
export const railWidth = gridStep * 4;

/** How many boxes the outline lists before it offers a filter: a dozen, about as many as a glance over the list takes in. */
export const outlineFilterCount = 12;

/** The widths the edge of the inspector is dragged between, and the width it starts at, in CSS pixels: no narrower than fifteen steps of the grid, so that a field and its label fit a line, and no wider than thirty, so that the canvas keeps the room and a line of the inspector stays short enough to read; it starts at twenty. */
export const inspectorWidths = {
  minimum: gridStep * 15,
  initial: gridStep * 20,
  maximum: gridStep * 30,
};

/** How strongly the grid draws a dragged box: the power the offset of the box from the nearest line of the grid is raised to, as a share of half a step. At three, a box the pointer would put a quarter of the way to the next line stays on the line, and one the pointer puts halfway lies halfway, so that the box rests on the grid unless the pointer is held well between two lines. */
export const magnetPower = 3;

/** Where a dragged box lies on one axis for where the pointer would put it: drawn to the nearest line of the grid, the more the nearer it is, by the magnet power, in whole CSS pixels. The place grows with the pointer without a jump and takes every value, so that the box follows the pointer smoothly, clings to the grid, and still lies between two lines where it is held there. Adding zero turns a negative zero into zero, as `snap` does. */
export const attractCoordinate = (value: number): number =>
  Math.round(
    Math.round(value / gridStep) * gridStep +
      (gridStep / 2) *
        Math.sign(value - Math.round(value / gridStep) * gridStep) *
        Math.abs((value - Math.round(value / gridStep) * gridStep) / (gridStep / 2)) ** magnetPower,
  ) + 0;

/** Where a dragged box lies for where the pointer would put it, drawn to the grid on each axis on its own, which a box moved by the pointer and a box dragged from the palette alike take. */
export const attract = (position: Position): Position => ({
  x: attractCoordinate(position.x),
  y: attractCoordinate(position.y),
});

/** Where a wire enters the input port at an index, from the top, of a box at a position: the middle of the row of the port, on the left edge of the box. */
export const inputAnchor = (position: Position, index: number): Position => ({
  x: position.x,
  y: position.y + headerHeight + portHeight * (index + 0.5),
});

/** Where a wire leaves the output port at an index, from the top, of a box at a position: the middle of the row of the port, on the right edge of the box. */
export const outputAnchor = (position: Position, index: number): Position => ({
  x: position.x + boxWidth,
  y: position.y + headerHeight + portHeight * (index + 0.5),
});

/** How far a pointer goes from where it pressed an output port or the canvas before the press is a drag, which draws a wire or pans the view, rather than a click, in CSS pixels of the viewport: far enough that a hand that trembles on a click drags nothing. */
export const dragThreshold = 4;

/** How far an arrow key pans the view, in CSS pixels of the viewport: the distance Chromium scrolls a page by for an arrow key, so that the canvas pans by keyboard as it scrolled in its panel before the editor drew the view itself. */
export const panStep = 40;

/** The levels the buttons and the keys zoom the view to, from the smallest to the largest: the levels of the page zoom of Chromium, from a quarter to five times, which a person already steps through in the browser. A pinch zooms between them freely, within the smallest and the largest. */
export const zoomLevels: ReadonlyArray<number> = [
  0.25, 0.33, 0.5, 0.67, 0.75, 0.8, 0.9, 1, 1.1, 1.25, 1.5, 1.75, 2, 2.5, 3, 4, 5,
];

/** The smallest zoom, the first of the levels. */
export const minimumZoom = 0.25;

/** The largest zoom, the last of the levels. */
export const maximumZoom = 5;

/** The height of a box with a count of rows of ports, the rows of the side with more ports: its header and its rows. */
export const boxHeight = (rows: number): number => headerHeight + portHeight * rows;

/** How far every cluster of controls floating over the canvas keeps from the edges of the canvas panel and from the other clusters, in CSS pixels of the panel: the spacing unit of Falkara Presentation times one and a half, so that the clusters lie off the edges as the panels are padded. */
export const floatMargin = gridStep * 0.75;

/** The width of the canvas panel below which its two clusters of controls would meet, in CSS pixels: the navigation whole, the actions, and the margins between them and the edges, thirty-six steps of the grid. Narrower, the navigation keeps the zoom level and the fit alone. */
export const compactCanvasWidth = gridStep * 36;

/** How high a cluster of controls floating over the canvas is, in CSS pixels of the panel: its buttons, as high as the rows of the palette, and the padding of the cluster around them. */
export const clusterHeight = 40;

/** How far a view fitted to the boxes keeps them from every edge of the free canvas, in CSS pixels of the panel: two steps of the grid from the top and the sides, and at the bottom clear of the clusters of controls, twice their height and margins, as they wrap to two rows in a narrow canvas, so that no box ends up under them. */
export const fitInsets = {
  top: gridStep * 2,
  side: gridStep * 2,
  bottom: (clusterHeight + floatMargin) * 2 + floatMargin,
};

/** The narrowest the free canvas between the panels may be before the panels fold to their rails, the inspector first, in CSS pixels: about thirty steps of the grid, room for a few boxes and the clusters. */
export const narrowFreeWidth = gridStep * 30;

/** How the floating frame of the editor lies over the canvas, which fills the window, in CSS pixels from the edges of the canvas panel: the free canvas, between the palette and the inspector, from `start` to `end`; and the row of the clusters along its bottom, from `start` to `barsEnd`, which reaches under the inspector to the edge of the window where the inspector ends above it. */
export interface Frame {
  /** How far the free canvas starts from the left edge: past the palette and a margin on either side of it. */
  readonly start: number;
  /** How far the free canvas ends from the right edge: short of the inspector and a margin on either side of it. */
  readonly end: number;
  /** How far the row of the clusters ends from the right edge. */
  readonly barsEnd: number;
}

/**
 * The frame of the editor over its canvas: the palette at the left and the inspector at the top right, each `floatMargin` off the edges of the window, and the free canvas between them, as `Frame` says.
 *
 * @param palette The width of the palette, or of its rail.
 * @param inspector The width of the inspector, or of its rail, and its height as the browser lays it out, unknown until it is measured, when it is taken to reach the bottom.
 * @param height The height of the canvas panel, unknown until it is measured.
 */
export const frameOf = (
  palette: number,
  inspector: { readonly width: number; readonly height: number | null },
  height: number | null,
): Frame => {
  const end = floatMargin * 2 + inspector.width;
  return {
    start: floatMargin * 2 + palette,
    end,
    barsEnd:
      height !== null &&
      inspector.height !== null &&
      floatMargin + inspector.height + floatMargin <= height - floatMargin - clusterHeight
        ? floatMargin
        : end,
  };
};

/** The room a view fitted to boxes shows them in: the free canvas of a frame in a panel of a size, clear of `fitInsets`, in CSS pixels of the panel. */
export const roomOf = (
  frame: Frame,
  panel: { readonly width: number; readonly height: number },
): Bounds => ({
  x: frame.start + fitInsets.side,
  y: fitInsets.top,
  width: Math.max(panel.width - frame.start - frame.end - fitInsets.side * 2, 1),
  height: Math.max(panel.height - fitInsets.top - fitInsets.bottom, 1),
});

/** A rectangle of the canvas: its top left corner and its size, in CSS pixels of the canvas. */
export interface Bounds {
  /** Where its left edge lies. */
  readonly x: number;
  /** Where its top edge lies. */
  readonly y: number;
  /** Its width. */
  readonly width: number;
  /** Its height. */
  readonly height: number;
}

/** The smallest rectangle that holds every rectangle of a list, if it holds any. */
export const union = (bounds: ReadonlyArray<Bounds>): Bounds | undefined =>
  bounds.length === 0
    ? undefined
    : {
        x: Math.min(...bounds.map((each) => each.x)),
        y: Math.min(...bounds.map((each) => each.y)),
        width:
          Math.max(...bounds.map((each) => each.x + each.width)) -
          Math.min(...bounds.map((each) => each.x)),
        height:
          Math.max(...bounds.map((each) => each.y + each.height)) -
          Math.min(...bounds.map((each) => each.y)),
      };

/** The view that shows a rectangle of the canvas whole in the middle of a room of the panel, as `roomOf` gives it: as large as the room allows, but no larger than a largest zoom, and no smaller than the smallest zoom of the view. */
export const fit = (
  bounds: Bounds,
  room: Bounds,
  largest: number,
): { x: number; y: number; zoom: number } => {
  const zoom = Math.min(
    Math.max(
      Math.min(room.width / Math.max(bounds.width, 1), room.height / Math.max(bounds.height, 1)),
      minimumZoom,
    ),
    largest,
  );
  return {
    x: room.x + room.width / 2 - (bounds.x + bounds.width / 2) * zoom,
    y: room.y + room.height / 2 - (bounds.y + bounds.height / 2) * zoom,
    zoom,
  };
};

/** The view zoomed to a level with a point of the panel staying where it is, as the point under the cursor stays under it as a wheel zooms. */
export const zoomAbout = (
  view: { readonly x: number; readonly y: number; readonly zoom: number },
  zoom: number,
  point: Position,
): { x: number; y: number; zoom: number } => ({
  x: point.x - (point.x - view.x) * (zoom / view.zoom),
  y: point.y - (point.y - view.y) * (zoom / view.zoom),
  zoom,
});

/** How much a wheel zooms the view by for every CSS pixel it scrolls with Command or Control held, or a pinch of a trackpad, which the browser sends so: the factor of the zoom is e raised to the scroll times this, so that a notch of a wheel of a mouse, a hundred pixels, zooms by a little over a quarter, and the fine steps of a trackpad zoom smoothly. */
export const wheelZoomRate = 0.0025;

/** How far a dragged box is drawn to line up with an edge or the middle of a box beside it, in CSS pixels of the screen, at every zoom: as far as the hand of a person lets a box rest near a line without meaning it to stay off it. */
export const alignThreshold = 6;

/** How far from an input port a dragged wire is drawn to it, in CSS pixels of the screen, at every zoom: generous, as the wire snaps only to a port that takes it, so that it never needs precise aiming. */
export const snapRadius = 40;

/** The smallest size the glyph of a box is drawn at on the screen, in CSS pixels, however far the view zooms out: twelve, three quarters of its own sixteen, below which two glyphs are no longer told apart at a glance, as its title, not drawn there, leaves the glyph to stand for the box. */
export const minimumGlyphSize = 12;

/** The zoom below which the names of the ports are not drawn, as they would be smaller than nine CSS pixels, too small to read, and the zoom below which the titles of the boxes are not drawn, for the same reason, their glyph standing for them. */
export const labelZooms = { ports: 0.65, titles: 0.55 };

/** The zooms between which the dots of the grid fade out, as the view zooms out: at the larger the grid is drawn whole, at the smaller not at all, so that a canvas zoomed far out shows the boxes rather than a haze of dots. */
export const gridFadeZooms = { full: 0.6, none: 0.3 };

/** How wide the target of a wire is, its path unseen, in CSS pixels of the canvas: wide enough that a thin wire need not be hit exactly, narrow enough that two wires side by side stay two targets. */
export const wireTargetWidth = 12;

/** How far Shift and an arrow key move the selected boxes, four steps of the grid, where an arrow key alone moves them by one. */
export const largeStep = gridStep * 4;

/** How far a duplicate or a paste of boxes lies from what it was copied from, down and to the right, when no cursor places it: two steps of the grid, so that the copy is seen beside the original rather than over it. */
export const copyOffset = gridStep * 2;

/** Whether a point of the canvas lies over the input port at an index, from the top, of a box at a position: within the row of the port, from the outer edge of its handle to the middle of the box, where the output ports begin. */
export const isOverInput = (point: Position, position: Position, index: number): boolean =>
  point.x >= position.x - handleSize / 2 &&
  point.x <= position.x + boxWidth / 2 &&
  point.y >= position.y + headerHeight + portHeight * index &&
  point.y < position.y + headerHeight + portHeight * (index + 1);

/** How far a wire keeps from every box it goes around: half a step of the grid, the spacing unit, so that a wire never touches a box, let alone runs over it. */
export const wireClearance = gridStep / 2;

/** How far a wire runs straight out of its output port and into its input port before it turns: a step of the grid, past the clearance, so that a wire always leaves its box and enters the next square to their edges. */
export const wireLead = gridStep;

/** What a turn costs a route, as a length in CSS pixels: two steps of the grid, so that a route takes a detour of up to that length rather than turn once more, and reads as few straight runs. */
export const bendCost = gridStep * 2;

/** The radius a wire turns on, half a step of the grid, or less where a run is shorter than a step, so that every turn is round. */
export const cornerRadius = gridStep / 2;

/** The directions a route runs in, east and west along a row, south and north along a column, as the steps of the indices of the lines it runs between; each direction and its reverse are next to each other, so that the reverse of the one at an index is at the index with its lowest bit flipped. */
const directions: ReadonlyArray<{ readonly di: number; readonly dj: number }> = [
  { di: 1, dj: 0 },
  { di: -1, dj: 0 },
  { di: 0, dj: 1 },
  { di: 0, dj: -1 },
];

/**
 * The route of a wire from an output anchor to an input anchor around every box: the points it runs through, from the one to the other, in straight runs along rows and columns. It leaves the output to the right and enters the input from the left, each by the lead, and between them keeps the clearance from every box, the boxes of its own ports too, so that it never runs over a box, nor under one, where the box would hide it.
 *
 * The route runs on the lines of its ends, of the edges of every box widened by the clearance, and of the middle between every two such lines next to each other, so that it goes down the middle of a gap between boxes. Of the routes on them it takes the one shortest by length and by the cost of its turns, found by Dijkstra's algorithm over the points where the lines cross and the direction the route arrives in, never turning back on itself. A box over an end of the route, which it cannot keep clear of, is not gone around; where the other boxes still leave no way, as where they wall an end in, the route runs straight from end to end.
 */
export const wireRoute = (
  from: Position,
  to: Position,
  obstacles: ReadonlyArray<Bounds>,
): ReadonlyArray<Position> => {
  // Where the route turns away from its output and toward its input, a lead from each.
  const start = { x: from.x + wireLead, y: from.y };
  const end = { x: to.x - wireLead, y: to.y };
  // Every box widened by the clearance, which the route may run along and never into; but a box over an end of the route, as one laid over the port of another, which the route cannot keep clear of, so that the route still goes around every other.
  const blocks = obstacles
    .map((obstacle) => ({
      left: obstacle.x - wireClearance,
      right: obstacle.x + obstacle.width + wireClearance,
      top: obstacle.y - wireClearance,
      bottom: obstacle.y + obstacle.height + wireClearance,
    }))
    .filter(
      (block) =>
        ![start, end].some(
          (point) =>
            point.x > block.left &&
            point.x < block.right &&
            point.y > block.top &&
            point.y < block.bottom,
        ),
    );
  // The lines of the route on one axis, from the coordinates on it: each coordinate once, and the middle between every two next to each other, in order.
  const linesOf = (coordinates: ReadonlyArray<number>): ReadonlyArray<number> => {
    const sorted = [...new Set(coordinates)].sort((a, b) => a - b);
    return [
      ...new Set([
        ...sorted,
        ...sorted.flatMap((coordinate, index) =>
          index === 0 ? [] : [((sorted[index - 1] ?? coordinate) + coordinate) / 2],
        ),
      ]),
    ].sort((a, b) => a - b);
  };
  const xs = linesOf([start.x, end.x, ...blocks.flatMap((block) => [block.left, block.right])]);
  const ys = linesOf([start.y, end.y, ...blocks.flatMap((block) => [block.top, block.bottom])]);
  const startNode = xs.indexOf(start.x) * ys.length + ys.indexOf(start.y);
  const endNode = xs.indexOf(end.x) * ys.length + ys.indexOf(end.y);
  // The cost of the cheapest way found to every point in every direction it may arrive in, and the state it came from.
  const cost = new Float64Array(xs.length * ys.length * directions.length).fill(Infinity);
  const previous = new Int32Array(xs.length * ys.length * directions.length).fill(-1);
  // A binary heap of states by cost, the cheapest at its root.
  const heap: Array<{ readonly cost: number; readonly state: number }> = [];
  const push = (entry: { readonly cost: number; readonly state: number }) => {
    heap.push(entry);
    for (let index = heap.length - 1; index > 0;) {
      const parent = (index - 1) >> 1;
      const above = heap[parent];
      if (above === undefined || above.cost <= entry.cost) break;
      heap[index] = above;
      heap[parent] = entry;
      index = parent;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (top === undefined || last === undefined || heap.length === 0) return top;
    heap[0] = last;
    for (let index = 0; ;) {
      const left = index * 2 + 1;
      const smallest = [left, left + 1].reduce(
        (best, child) =>
          (heap[child]?.cost ?? Infinity) < (heap[best]?.cost ?? Infinity) ? child : best,
        index,
      );
      if (smallest === index) break;
      const child = heap[smallest];
      if (child === undefined) break;
      heap[smallest] = last;
      heap[index] = child;
      index = smallest;
    }
    return top;
  };
  // The route arrives at its start going east, out of its output.
  cost[startNode * directions.length] = 0;
  push({ cost: 0, state: startNode * directions.length });
  for (let entry = pop(); entry !== undefined; entry = pop()) {
    if (entry.cost > (cost[entry.state] ?? Infinity)) continue;
    const node = Math.floor(entry.state / directions.length);
    const arrived = entry.state % directions.length;
    const i = Math.floor(node / ys.length);
    const j = node % ys.length;
    directions.forEach(({ di, dj }, direction) => {
      const x = xs[i];
      const y = ys[j];
      const nextX = xs[i + di];
      const nextY = ys[j + dj];
      // The route never turns back on itself.
      if (direction === (arrived ^ 1) || x === undefined || y === undefined) return;
      if (nextX === undefined || nextY === undefined) return;
      const next = (i + di) * ys.length + (j + dj);
      // A run that crosses into a box widened by the clearance, or ends within one, is no way, save at the end of the route.
      const isBlocked = blocks.some(
        (block) =>
          (dj === 0
            ? y > block.top &&
              y < block.bottom &&
              Math.max(x, nextX) > block.left &&
              Math.min(x, nextX) < block.right
            : x > block.left &&
              x < block.right &&
              Math.max(y, nextY) > block.top &&
              Math.min(y, nextY) < block.bottom) ||
          (next !== endNode &&
            nextX > block.left &&
            nextX < block.right &&
            nextY > block.top &&
            nextY < block.bottom),
      );
      if (isBlocked) return;
      const state = next * directions.length + direction;
      const reached =
        entry.cost +
        Math.abs(nextX - x) +
        Math.abs(nextY - y) +
        (direction === arrived ? 0 : bendCost);
      if (reached >= (cost[state] ?? Infinity)) return;
      cost[state] = reached;
      previous[state] = entry.state;
      push({ cost: reached, state });
    });
  }
  // The cheapest arrival at the end of the route, which then runs east into its input: a turn to do so costs as any other, and an arrival going west would turn back on itself.
  const arrival = [0, 2, 3].reduce<{ readonly cost: number; readonly state: number } | undefined>(
    (best, direction) => {
      const state = endNode * directions.length + direction;
      const total = (cost[state] ?? Infinity) + (direction === 0 ? 0 : bendCost);
      return total < (best?.cost ?? Infinity) ? { cost: total, state } : best;
    },
    undefined,
  );
  if (arrival === undefined || startNode < 0 || endNode < 0) return [from, to];
  // The points of the route from its start to its end, then from its output to its input, without the points on a straight run.
  const states: Array<number> = [];
  for (let state = arrival.state; state !== -1; state = previous[state] ?? -1)
    states.unshift(state);
  const points = [
    from,
    ...states.map((state) => {
      const node = Math.floor(state / directions.length);
      return { x: xs[Math.floor(node / ys.length)] ?? 0, y: ys[node % ys.length] ?? 0 };
    }),
    to,
  ];
  return points.filter((point, index) => {
    const before = points[index - 1];
    const after = points[index + 1];
    return (
      before === undefined ||
      after === undefined ||
      !(
        (before.x === point.x && point.x === after.x) ||
        (before.y === point.y && point.y === after.y)
      )
    );
  });
};

/** A line a dragged box was drawn to, along an edge or the middle of a box beside it: vertical at a place on the x axis, or horizontal on the y axis, and the stretch of the other axis it runs over, from the one box to the other. */
export interface Guide {
  /** The axis the place lies on: `x` for a vertical line, `y` for a horizontal one. */
  readonly axis: 'x' | 'y';
  /** Where the line lies on its axis. */
  readonly at: number;
  /** Where the line starts on the other axis. */
  readonly from: number;
  /** Where the line ends on the other axis. */
  readonly to: number;
}

/**
 * Where a dragged box lies for where the pointer would put it, and the lines it is drawn to: on each axis, where an edge or the middle of the box comes within the align threshold of an edge or the middle of another box, over the zoom, it lies on it, the nearest of them, and a guide shows the line between the two boxes; else it is drawn to the grid, as `attract` draws it.
 */
export const align = (
  moving: Bounds,
  others: ReadonlyArray<Bounds>,
  zoom: number,
): { readonly position: Position; readonly guides: ReadonlyArray<Guide> } => {
  // The lines of a rectangle on an axis: its two edges and its middle.
  const linesOf = (bounds: Bounds, axis: 'x' | 'y') =>
    axis === 'x'
      ? [bounds.x, bounds.x + bounds.width / 2, bounds.x + bounds.width]
      : [bounds.y, bounds.y + bounds.height / 2, bounds.y + bounds.height];
  const onAxis = (axis: 'x' | 'y') => {
    const best = others
      .flatMap((other) =>
        linesOf(moving, axis).flatMap((line) =>
          linesOf(other, axis).map((target) => ({ other, shift: target - line, at: target })),
        ),
      )
      .filter(({ shift }) => Math.abs(shift) <= alignThreshold / zoom)
      .sort((a, b) => Math.abs(a.shift) - Math.abs(b.shift))[0];
    const start = axis === 'x' ? moving.x : moving.y;
    if (best === undefined) return { place: attractCoordinate(start), guides: [] };
    // Every other box on the line the box lies on now, each with a guide to it.
    const place = start + best.shift;
    const moved = axis === 'x' ? { ...moving, x: place } : { ...moving, y: place };
    const guides = others
      .filter((other) => linesOf(other, axis).includes(best.at))
      .map((other): Guide => {
        const across =
          axis === 'x'
            ? [moved.y, moved.y + moved.height, other.y, other.y + other.height]
            : [moved.x, moved.x + moved.width, other.x, other.x + other.width];
        return { axis, at: best.at, from: Math.min(...across), to: Math.max(...across) };
      });
    return { place: Math.round(place) + 0, guides };
  };
  const x = onAxis('x');
  const y = onAxis('y');
  return { position: { x: x.place, y: y.place }, guides: [...x.guides, ...y.guides] };
};

/** The path of a wire through the points of its route as SVG writes it: straight runs, each turn rounded by the corner radius, or by half the shorter of its two runs where that is less, so that two turns never overlap. */
export const wirePath = (points: ReadonlyArray<Position>): string =>
  points
    .map((point, index) => {
      const before = points[index - 1];
      const after = points[index + 1];
      if (before === undefined) return `M ${point.x} ${point.y}`;
      if (after === undefined) return `L ${point.x} ${point.y}`;
      const into = Math.hypot(point.x - before.x, point.y - before.y);
      const outOf = Math.hypot(after.x - point.x, after.y - point.y);
      const radius = Math.min(cornerRadius, into / 2, outOf / 2);
      // Where the turn starts, a radius before the point along the run into it, and where it ends, a radius after it along the run out of it.
      return `L ${point.x - ((point.x - before.x) / into) * radius} ${point.y - ((point.y - before.y) / into) * radius} Q ${point.x} ${point.y} ${point.x + ((after.x - point.x) / outOf) * radius} ${point.y + ((after.y - point.y) / outOf) * radius}`;
    })
    .join(' ');
