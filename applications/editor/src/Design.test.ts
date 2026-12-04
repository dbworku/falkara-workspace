import { describe, expect, it } from '@effect/vitest';
import { Exit, Rational, Schema } from 'effect';

import * as Design from '#src/Design';
import * as Palette from '#src/Palette';

import accumulator from '../designs/Accumulator.wiring.json';
import twice from '../designs/Twice.design.json';

/** A design of two boxes with a wire from the first into the second. */
const wired: Design.Design = {
  boxes: [
    {
      id: 'box-1',
      primitive: 'MealyMachine.make',
      position: { x: 32, y: 32 },
      parameters: { structure: 'counter' },
    },
    {
      id: 'box-2',
      primitive: 'MealyMachine.mapOutput',
      position: { x: 320, y: 64 },
      parameters: {},
    },
  ],
  wires: [{ from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'machine' } }],
};

describe('fromJson', () => {
  it('reads the design that toJson wrote', () => {
    const json = Design.toJson(wired);

    expect(
      Exit.match(json, { onFailure: Exit.failCause, onSuccess: Design.fromJson }),
    ).toStrictEqual(Exit.succeed(wired));
  });

  it('reads a design written by hand', () => {
    const design = Design.fromJson(
      '{"boxes":[{"id":"a","primitive":"MealyMachine.make","position":{"x":0,"y":0},"parameters":{}}],"wires":[]}',
    );

    expect(design).toStrictEqual(
      Exit.succeed({
        boxes: [
          { id: 'a', primitive: 'MealyMachine.make', position: { x: 0, y: 0 }, parameters: {} },
        ],
        wires: [],
      }),
    );
  });

  it('reads the sample design of the program `design`, `designs/Twice.design.json`', () => {
    const design = Schema.decodeExit(Design.Design)(twice);

    expect(Exit.map(design, (design) => design.boxes.map((box) => box.primitive))).toStrictEqual(
      Exit.succeed([
        'MealyMachine.make',
        'MealyMachine.make',
        'MealyMachine.mapOutput',
        'MealyMachine.series',
        'MealyMachine.behavior',
      ]),
    );
  });

  it('reads the diagram of signals `designs/Accumulator.wiring.json` with the values of its parameters, and writes them back as it read them', () => {
    const design = Schema.decodeUnknownExit(Design.Design)(accumulator);

    expect(
      Exit.map(design, (decoded) => decoded.boxes.map((box) => box.values ?? null)),
    ).toStrictEqual(
      Exit.succeed([
        { inputs: { opening: [Rational.fromBigInt(1n)], rest: Rational.fromBigInt(2n) } },
        { initial: Rational.fromBigInt(0n) },
        null,
        null,
      ]),
    );
    expect(
      Exit.match(design, {
        onFailure: Exit.failCause,
        onSuccess: Schema.encodeExit(Design.Design),
      }),
    ).toStrictEqual(Exit.succeed(accumulator));
  });

  it('reads a rational number in lowest terms, its sign on the numerator', () => {
    expect(
      Exit.map(
        Design.fromJson(
          '{"boxes":[{"id":"a","primitive":"Wiring.delay","position":{"x":0,"y":0},"parameters":{},"values":{"initial":{"numerator":"6","denominator":"4"}}}],"wires":[]}',
        ),
        (design) => design.boxes[0]?.values,
      ),
    ).toStrictEqual(Exit.succeed({ initial: Rational.makeUnsafe(3n, 2n) }));
  });

  it.each([
    ['a denominator of zero', '{"numerator":"1","denominator":"0"}'],
    ['a negative denominator', '{"numerator":"1","denominator":"-2"}'],
    ['a numerator that is no integer', '{"numerator":"1.5","denominator":"2"}'],
    ['a number in place of a string', '{"numerator":1,"denominator":2}'],
  ])('refuses a value with %s', (_, value) => {
    expect(
      Exit.isFailure(
        Design.fromJson(
          `{"boxes":[{"id":"a","primitive":"Wiring.delay","position":{"x":0,"y":0},"parameters":{},"values":{"initial":${value}}}],"wires":[]}`,
        ),
      ),
    ).toBe(true);
  });

  it('refuses a text that is not JSON', () => {
    expect(Exit.isFailure(Design.fromJson('{"boxes":'))).toBe(true);
  });

  it('refuses a box without a position', () => {
    expect(
      Exit.isFailure(
        Design.fromJson('{"boxes":[{"id":"a","primitive":"p","parameters":{}}],"wires":[]}'),
      ),
    ).toBe(true);
  });

  it('refuses two boxes of one id', () => {
    const design = Design.toJson({ boxes: [...wired.boxes, ...wired.boxes], wires: [] });

    expect(Exit.isFailure(design)).toBe(true);
  });

  it('refuses a wire to a box the design does not have', () => {
    const design = Design.toJson({
      boxes: wired.boxes,
      wires: [{ from: { box: 'box-1', port: 'machine' }, to: { box: 'box-3', port: 'machine' } }],
    });

    expect(Exit.isFailure(design)).toBe(true);
  });

  it('refuses two wires into one input port', () => {
    const design = Design.toJson({ boxes: wired.boxes, wires: [...wired.wires, ...wired.wires] });

    expect(Exit.isFailure(design)).toBe(true);
  });
});

describe('isSameElaboration', () => {
  it('takes a design with a box moved for the same, as Lean reads no position', () => {
    expect(Design.isSameElaboration(wired, Design.move('box-2', { x: 8, y: 16 })(wired))).toBe(
      true,
    );
  });

  it('tells a design apart from one with a parameter written anew or a wire removed', () => {
    expect(
      Design.isSameElaboration(wired, Design.setParameter('box-1', 'structure', 'toggle')(wired)),
    ).toBe(false);
    expect(
      Design.isSameElaboration(wired, Design.disconnect({ box: 'box-2', port: 'machine' })(wired)),
    ).toBe(false);
  });
});

describe('add', () => {
  it('places a box after the others', () => {
    const box = {
      id: 'box-3',
      primitive: 'MealyMachine.series',
      position: { x: 0, y: 0 },
      parameters: {},
    };

    expect(Design.add(box)(wired).boxes).toStrictEqual([...wired.boxes, box]);
  });
});

describe('move', () => {
  it('moves the box of the id and no other', () => {
    const moved = Design.move('box-2', { x: 8, y: 16 })(wired);

    expect(moved.boxes.map((box) => box.position)).toStrictEqual([
      { x: 32, y: 32 },
      { x: 8, y: 16 },
    ]);
  });
});

describe('remove', () => {
  it('removes the box with every wire that left or entered it', () => {
    expect(Design.remove('box-1')(wired)).toStrictEqual({
      boxes: wired.boxes.slice(1),
      wires: [],
    });
  });
});

describe('connect', () => {
  it('draws a wire in place of the one that entered the same input port', () => {
    const wire = { from: { box: 'box-1', port: 'other' }, to: { box: 'box-2', port: 'machine' } };

    expect(Design.connect(wire)(wired).wires).toStrictEqual([wire]);
  });

  it('keeps the wires into other input ports', () => {
    const wire = { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'second' } };

    expect(Design.connect(wire)(wired).wires).toStrictEqual([...wired.wires, wire]);
  });
});

describe('disconnect', () => {
  it('removes the wire that enters the input port', () => {
    expect(Design.disconnect({ box: 'box-2', port: 'machine' })(wired).wires).toStrictEqual([]);
  });
});

describe('setParameter', () => {
  it('writes the parameter of the box of the id and keeps the others', () => {
    const written = Design.setParameter('box-1', 'structure', 'toggle')(wired);

    expect(written.boxes.map((box) => box.parameters)).toStrictEqual([{ structure: 'toggle' }, {}]);
  });
});

describe('setValue', () => {
  it('gives the value of a parameter of the box of the id, keeps its others, and tells the design apart', () => {
    const written = Design.setValue(
      'box-1',
      'factor',
      Rational.fromBigInt(2n),
    )(Design.setValue('box-1', 'state', Rational.fromBigInt(0n))(wired));

    expect(written.boxes.map((box) => box.values)).toStrictEqual([
      { state: Rational.fromBigInt(0n), factor: Rational.fromBigInt(2n) },
      undefined,
    ]);
    expect(Design.isSameElaboration(written, wired)).toBe(false);
  });
});

describe('rename', () => {
  it('names the box of the id, trimmed, and takes the name away for an empty one', () => {
    const named = Design.rename('box-1', '  Counter ')(wired);

    expect(named.boxes.map((box) => box.name)).toStrictEqual(['Counter', undefined]);
    expect(Design.rename('box-1', ' ')(named).boxes[0]).toStrictEqual(wired.boxes[0]);
  });

  it('changes nothing Lean reads', () => {
    expect(Design.isSameElaboration(Design.rename('box-2', 'Doubled')(wired), wired)).toBe(true);
  });
});

describe('setPackage', () => {
  const shipped = Design.setPackage({ name: '@acme/wired', kind: 'library' })(wired);

  it('keeps the package through every change of the boxes and the wires', () => {
    const changed = [
      Design.move('box-1', { x: 64, y: 64 }),
      Design.rename('box-1', 'Counter'),
      Design.setParameter('box-1', 'structure', 'counter'),
      Design.disconnect({ box: 'box-2', port: 'input' }),
      Design.remove('box-2'),
    ].map((change) => change(shipped).package);

    expect(changed).toEqual(changed.map(() => ({ name: '@acme/wired', kind: 'library' })));
  });

  it('takes the package away where none is given', () => {
    expect('package' in Design.setPackage(null)(shipped)).toBe(false);
  });
});

describe('unfold', () => {
  /** Two accumulators in series between an input and an output, as `theory/TranslatorTest/Checker/Design/Derived.lean` unfolds them. */
  const twoAccumulators: Design.Design = {
    boxes: [
      { id: 'values', primitive: 'Wiring.input', position: { x: 0, y: 0 }, parameters: {} },
      { id: 'first', primitive: 'Derived.accumulator', position: { x: 0, y: 0 }, parameters: {} },
      { id: 'second', primitive: 'Derived.accumulator', position: { x: 0, y: 0 }, parameters: {} },
      { id: 'result', primitive: 'Wiring.output', position: { x: 0, y: 0 }, parameters: {} },
    ],
    wires: [
      { from: { box: 'values', port: 'signal' }, to: { box: 'first', port: 'input' } },
      { from: { box: 'first', port: 'output' }, to: { box: 'second', port: 'input' } },
      { from: { box: 'second', port: 'output' }, to: { box: 'result', port: 'signal' } },
    ],
  };

  it('unfolds every derived box into the boxes and the wires the checker unfolds it into', () => {
    const unfolded = Design.unfold(Palette.derived)(twoAccumulators);

    expect(unfolded.boxes.map((box) => `${box.id} ${box.primitive}`)).toStrictEqual([
      'values Wiring.input',
      'first-previous Wiring.delay',
      'first-sum Operation.add',
      'second-previous Wiring.delay',
      'second-sum Operation.add',
      'result Wiring.output',
    ]);
    expect(
      unfolded.wires.map(
        (wire) => `${wire.from.box} ${wire.from.port} → ${wire.to.box} ${wire.to.port}`,
      ),
    ).toStrictEqual([
      'second-sum output → result signal',
      'values signal → first-sum first',
      'first-previous output → first-sum second',
      'first-sum output → first-previous input',
      'first-sum output → second-sum first',
      'second-previous output → second-sum second',
      'second-sum output → second-previous input',
    ]);
    expect(unfolded.boxes.find((box) => box.id === 'first-previous')?.values).toStrictEqual({
      initial: Rational.fromBigInt(0n),
    });
  });

  it('unfolds the one derived box it is given, and a design without one into itself', () => {
    const unfolded = Design.unfoldOnce(Palette.derived, 'second')(twoAccumulators);

    expect(unfolded.boxes.map((box) => box.id)).toStrictEqual([
      'values',
      'first',
      'second-previous',
      'second-sum',
      'result',
    ]);
    expect(Design.unfold(Palette.derived)(Design.empty)).toBe(Design.empty);
  });

  it('gives the box of the design that a box of the unfolded design comes from', () => {
    expect(
      ['first-sum', 'values', 'elsewhere'].map((id) => Design.ownerOf(twoAccumulators, id)),
    ).toStrictEqual(['first', 'values', undefined]);
  });
});

describe('packageNameOf', () => {
  it('suggests the name of the file in lowercase, without its extensions', () => {
    expect(Design.packageNameOf('Running Sum.wiring.json')).toBe('running-sum');
  });

  it('suggests `design` for a design never opened or saved, and for a name of nothing npm takes', () => {
    expect([Design.packageNameOf(null), Design.packageNameOf('Проект.design.json')]).toEqual([
      'design',
      'design',
    ]);
  });
});
