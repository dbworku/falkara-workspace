import { describe, expect, it } from '@effect/vitest';
import * as Space from '@falkara/presentation/Space';
import * as Typography from '@falkara/presentation/Typography';
import { Array, Exit, Option, Rational } from 'effect';

import * as Geometry from '#src/Geometry';

describe('gridStep', () => {
  it('is the step of the space scale whose factor of body text is one, at the body text of the editor', () => {
    const step = Exit.map(
      Space.scale({ maximumBodyFontSize: Typography.defaultFontSize }),
      (steps) =>
        Option.map(
          Array.findFirst(steps, (step) => Rational.equals(step.factor, Rational.fromBigInt(1n))),
          (step) => [step.minimumSize, step.maximumSize],
        ),
    );

    expect(step).toStrictEqual(
      Exit.succeed(
        Option.some([
          Rational.fromNumberUnsafe(Geometry.gridStep),
          Rational.fromNumberUnsafe(Geometry.gridStep),
        ]),
      ),
    );
  });

  it('measures every length of a box and of placing one in whole steps', () => {
    expect(
      [
        Geometry.boxWidth,
        Geometry.headerHeight,
        Geometry.portHeight,
        Geometry.firstBoxOffset,
        Geometry.nextBoxOffset,
      ].map((length) => length % Geometry.gridStep),
    ).toStrictEqual([0, 0, 0, 0, 0]);
  });

  it('is twice the closest spacing of the dots, so that every dot drawn lies on the grid', () => {
    expect(Geometry.gridStep / Geometry.minimumDotSpacing).toBe(2);
  });

  it('puts both ends of every wire on lines of the grid for a box on the grid', () => {
    const position = { x: Geometry.gridStep * 3, y: Geometry.gridStep * 5 };

    expect(
      [0, 1, 2].flatMap((index) => {
        const input = Geometry.inputAnchor(position, index);
        const output = Geometry.outputAnchor(position, index);
        return [input.x, input.y, output.x, output.y].map((length) => length % Geometry.gridStep);
      }),
    ).toStrictEqual(Array.makeBy(12, () => 0));
  });
});

describe('snap', () => {
  it('brings a position to the nearest place on the grid', () => {
    expect(Geometry.snap({ x: Geometry.gridStep * 2.4, y: Geometry.gridStep * 2.6 })).toStrictEqual(
      { x: Geometry.gridStep * 2, y: Geometry.gridStep * 3 },
    );
  });

  it('keeps a position that lies on the grid', () => {
    expect(Geometry.snap({ x: Geometry.gridStep, y: 0 })).toStrictEqual({
      x: Geometry.gridStep,
      y: 0,
    });
  });

  it('brings a position left of or above the origin to the grid too, as the canvas has no edge', () => {
    expect(
      Geometry.snap({ x: Geometry.gridStep * -40.4, y: Geometry.gridStep * -0.2 }),
    ).toStrictEqual({ x: Geometry.gridStep * -40, y: 0 });
    expect(Object.is(Geometry.snap({ x: -1, y: -1 }).x, 0)).toBe(true);
  });
});

describe('zoomLevels', () => {
  it('rise from the smallest zoom to the largest, through the size of the canvas itself', () => {
    expect(Geometry.zoomLevels[0]).toBe(Geometry.minimumZoom);
    expect(Geometry.zoomLevels.at(-1)).toBe(Geometry.maximumZoom);
    expect(Geometry.zoomLevels).toContain(1);
    expect(
      Geometry.zoomLevels.every(
        (level, index) => index === 0 || level > (Geometry.zoomLevels[index - 1] ?? 0),
      ),
    ).toBe(true);
  });
});

describe('inputAnchor', () => {
  it('lies in the middle of the row of the port on the left edge of the box', () => {
    expect(Geometry.inputAnchor({ x: 100, y: 200 }, 1)).toStrictEqual({
      x: 100,
      y: 200 + Geometry.headerHeight + 1.5 * Geometry.portHeight,
    });
  });
});

describe('outputAnchor', () => {
  it('lies in the middle of the row of the port on the right edge of the box', () => {
    expect(Geometry.outputAnchor({ x: 100, y: 200 }, 0)).toStrictEqual({
      x: 100 + Geometry.boxWidth,
      y: 200 + Geometry.headerHeight + 0.5 * Geometry.portHeight,
    });
  });
});

describe('isOverInput', () => {
  it('holds over the row of the port, from the outer edge of its handle to the middle of the box', () => {
    const row = 200 + Geometry.headerHeight + Geometry.portHeight;

    expect(
      Geometry.isOverInput({ x: 100 - Geometry.handleSize / 2, y: row }, { x: 100, y: 200 }, 1),
    ).toBe(true);
    expect(
      Geometry.isOverInput(
        { x: 100 + Geometry.boxWidth / 2, y: row + Geometry.portHeight - 1 },
        { x: 100, y: 200 },
        1,
      ),
    ).toBe(true);
  });

  it('holds over neither the row above nor the row below, nor the side of the output ports', () => {
    const row = 200 + Geometry.headerHeight + Geometry.portHeight;

    expect(Geometry.isOverInput({ x: 120, y: row - 1 }, { x: 100, y: 200 }, 1)).toBe(false);
    expect(
      Geometry.isOverInput({ x: 120, y: row + Geometry.portHeight }, { x: 100, y: 200 }, 1),
    ).toBe(false);
    expect(
      Geometry.isOverInput({ x: 101 + Geometry.boxWidth / 2, y: row }, { x: 100, y: 200 }, 1),
    ).toBe(false);
  });
});

describe('wireRoute', () => {
  it('runs between two free anchors in two straight runs and a turn down the middle', () => {
    expect(Geometry.wireRoute({ x: 0, y: 0 }, { x: 200, y: 100 }, [])).toStrictEqual([
      { x: 0, y: 0 },
      { x: 100, y: 0 },
      { x: 100, y: 100 },
      { x: 200, y: 100 },
    ]);
  });

  it('goes around a box between the anchors, never over it, keeping the clearance', () => {
    const box = { x: 80, y: -40, width: 40, height: 80 };

    const route = Geometry.wireRoute({ x: 0, y: 0 }, { x: 200, y: 0 }, [box]);

    expect(route[0]).toStrictEqual({ x: 0, y: 0 });
    expect(route.at(-1)).toStrictEqual({ x: 200, y: 0 });
    // No point of any run lies within the box widened by the clearance.
    expect(
      route.slice(1).every((point, index) => {
        const before = route[index] ?? point;
        return [0, 0.25, 0.5, 0.75, 1].every((share) => {
          const x = before.x + (point.x - before.x) * share;
          const y = before.y + (point.y - before.y) * share;
          return !(
            x > box.x - Geometry.wireClearance &&
            x < box.x + box.width + Geometry.wireClearance &&
            y > box.y - Geometry.wireClearance &&
            y < box.y + box.height + Geometry.wireClearance
          );
        });
      }),
    ).toBe(true);
  });

  it('leaves its output and enters its input square by the lead, where the input lies left of the output', () => {
    const output = { x: 0, y: 0, width: 100, height: 64 };
    const input = { x: -40, y: 120, width: 100, height: 64 };

    const route = Geometry.wireRoute({ x: 100, y: 48 }, { x: -40, y: 168 }, [output, input]);

    expect(route[1]).toStrictEqual({ x: 100 + Geometry.wireLead, y: 48 });
    expect(route.at(-2)).toStrictEqual({ x: -40 - Geometry.wireLead, y: 168 });
    expect(route.length).toBeGreaterThan(4);
  });
});

describe('frameOf', () => {
  it('lays the free canvas between the palette and the inspector, each a margin off the window and off the canvas', () => {
    const frame = Geometry.frameOf(256, { width: 320, height: 100 }, 800);

    expect(frame.start).toBe(Geometry.floatMargin * 2 + 256);
    expect(frame.end).toBe(Geometry.floatMargin * 2 + 320);
  });

  it('runs the row of the clusters to the edge of the window where the inspector ends above it, and to the inspector where it reaches the row', () => {
    const height = 800;
    const row = height - Geometry.floatMargin * 3 - Geometry.clusterHeight;

    expect(Geometry.frameOf(256, { width: 320, height: row }, height).barsEnd).toBe(
      Geometry.floatMargin,
    );
    expect(Geometry.frameOf(256, { width: 320, height: row + 1 }, height).barsEnd).toBe(
      Geometry.floatMargin * 2 + 320,
    );
    // Until the inspector or the canvas is measured, the inspector is taken to reach the row.
    expect(Geometry.frameOf(256, { width: 320, height: null }, height).barsEnd).toBe(
      Geometry.floatMargin * 2 + 320,
    );
    expect(Geometry.frameOf(256, { width: 320, height: 100 }, null).barsEnd).toBe(
      Geometry.floatMargin * 2 + 320,
    );
  });
});

describe('fit', () => {
  it('shows the rectangle whole in the middle of the free canvas the insets leave, never larger than the largest zoom', () => {
    const panel = { width: 1280, height: 640 };
    const frame = Geometry.frameOf(256, { width: 320, height: 100 }, panel.height);
    const room = Geometry.roomOf(frame, panel);
    const view = Geometry.fit({ x: 0, y: 0, width: 1600, height: 200 }, room, 1);

    expect(room.x).toBe(frame.start + Geometry.fitInsets.side);
    expect(room.width).toBe(panel.width - frame.start - frame.end - Geometry.fitInsets.side * 2);
    expect(view.zoom).toBe(room.width / 1600);
    expect(view.x).toBeCloseTo(room.x);
    expect(Geometry.fit({ x: 0, y: 0, width: 100, height: 100 }, room, 1).zoom).toBe(1);
  });
});

describe('align', () => {
  it('draws a box to the edge of a box beside it within the threshold, with a guide, and to the grid elsewhere', () => {
    const other = { x: 0, y: 0, width: Geometry.boxWidth, height: 64 };
    const moving = { x: 3, y: 203, width: Geometry.boxWidth, height: 64 };

    expect(Geometry.align(moving, [other], 1)).toStrictEqual({
      position: { x: 0, y: Geometry.attractCoordinate(203) },
      guides: [{ axis: 'x', at: 0, from: 0, to: 267 }],
    });
    // Farther than the threshold over the zoom, the grid alone draws it.
    expect(Geometry.align({ ...moving, x: 8 }, [other], 1).guides).toStrictEqual([]);
  });
});

describe('wirePath', () => {
  it('draws straight runs and rounds every turn by the corner radius', () => {
    expect(
      Geometry.wirePath([
        { x: 0, y: 0 },
        { x: 100, y: 0 },
        { x: 100, y: 100 },
        { x: 200, y: 100 },
      ]),
    ).toBe(
      `M 0 0 L ${100 - Geometry.cornerRadius} 0 Q 100 0 100 ${Geometry.cornerRadius} L 100 ${100 - Geometry.cornerRadius} Q 100 100 ${100 + Geometry.cornerRadius} 100 L 200 100`,
    );
  });

  it('rounds a turn by half the shorter run where that is less than the radius', () => {
    expect(
      Geometry.wirePath([
        { x: 0, y: 0 },
        { x: 4, y: 0 },
        { x: 4, y: 100 },
      ]),
    ).toBe('M 0 0 L 2 0 Q 4 0 4 2 L 4 100');
  });
});
