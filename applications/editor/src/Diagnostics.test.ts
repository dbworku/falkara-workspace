import { describe, expect, it } from '@effect/vitest';
import { Exit, Rational } from 'effect';

import * as Diagnostics from '#src/Diagnostics';

describe('fromJson', () => {
  it('reads diagnostics written without terms as giving none, as the sample of the design does', () => {
    expect(
      Diagnostics.fromJson(`{ "design": "Twice", "accepted": false,
        "refusals": [ { "kind": "wireMismatch", "box": "box-4", "port": "second",
                        "message": "The wire into \`second\` of \`box-4\` carries \`MealyMachine String Rat\`, and the port takes \`MealyMachine Rat ?Output\`." } ],
        "types": { "box-1": "MealyMachine Rat Rat" } }`),
    ).toStrictEqual(
      Exit.succeed({
        design: 'Twice',
        accepted: false,
        refusals: [
          {
            kind: 'wireMismatch',
            box: 'box-4',
            port: 'second',
            message:
              'The wire into `second` of `box-4` carries `MealyMachine String Rat`, and the port takes `MealyMachine Rat ?Output`.',
          },
        ],
        types: { 'box-1': 'MealyMachine Rat Rat' },
        terms: {},
      }),
    );
  });

  it('reads the term of every box the kernel checked', () => {
    expect(
      Diagnostics.fromJson(
        '{"design":"Twice","accepted":true,"refusals":[],"types":{"box-3":"MealyMachine Rat Rat"},"terms":{"box-3":{"lean":"MealyMachine.mapOutput box2 fun total => total * 2","effect":"MealyMachine.mapOutput(box2, (total: Rational.Rational) => Rational.multiply(total, Rational.fromBigInt(2n)))","binding":"box3"}}}',
      ),
    ).toStrictEqual(
      Exit.succeed({
        design: 'Twice',
        accepted: true,
        refusals: [],
        types: { 'box-3': 'MealyMachine Rat Rat' },
        terms: {
          'box-3': {
            lean: 'MealyMachine.mapOutput box2 fun total => total * 2',
            effect:
              'MealyMachine.mapOutput(box2, (total: Rational.Rational) => Rational.multiply(total, Rational.fromBigInt(2n)))',
            binding: 'box3',
          },
        },
      }),
    );
  });

  it('reads a refusal of every kind the schema of the diagnostics names, as the program `design` wrote it from the theory', () => {
    expect(
      Diagnostics.refusalKinds.map((kind) =>
        Exit.map(
          Diagnostics.fromJson(
            JSON.stringify({
              design: 'Editor',
              accepted: false,
              refusals: [{ kind, box: 'box-1', message: 'A refusal.' }],
              types: {},
            }),
          ),
          (diagnostics) => diagnostics.refusals.map((refusal) => refusal.kind),
        ),
      ),
    ).toStrictEqual(Diagnostics.refusalKinds.map((kind) => Exit.succeed([kind])));
  });

  it('reads the run of a diagram of signals, its term, its state and the values the kernel computed', () => {
    expect(
      Diagnostics.fromJson(
        JSON.stringify({
          design: 'Accumulator',
          accepted: true,
          refusals: [],
          types: {},
          run: {
            inputs: ['box-1'],
            outputs: [
              { denominator: '1', numerator: '1' },
              {
                first: { numerator: '-6', denominator: '4' },
                second: { numerator: '0', denominator: '1' },
              },
            ],
            state: {
              _tag: 'Pair',
              first: { _tag: 'Unit' },
              second: { _tag: 'Delay', id: 'box-2' },
            },
            term: {
              _tag: 'Feedback',
              body: {
                _tag: 'Series',
                first: {
                  _tag: 'OfFunction',
                  domain: {
                    _tag: 'Pair',
                    first: { _tag: 'Rational' },
                    second: { _tag: 'Boolean' },
                  },
                  selection: {
                    _tag: 'Pair',
                    first: { _tag: 'First', of: { _tag: 'Whole' } },
                    second: { _tag: 'Second', of: { _tag: 'Whole' } },
                  },
                },
                second: {
                  _tag: 'Parallel',
                  first: { _tag: 'Identity', type: { _tag: 'Unit' } },
                  second: { _tag: 'Box', id: 'box-4' },
                },
              },
            },
          },
        }),
      ),
    ).toStrictEqual(
      Exit.succeed({
        design: 'Accumulator',
        accepted: true,
        refusals: [],
        types: {},
        terms: {},
        run: {
          inputs: ['box-1'],
          outputs: [
            Rational.fromBigInt(1n),
            { first: Rational.makeUnsafe(-3n, 2n), second: Rational.fromBigInt(0n) },
          ],
          state: { _tag: 'Pair', first: { _tag: 'Unit' }, second: { _tag: 'Delay', id: 'box-2' } },
          term: {
            _tag: 'Feedback',
            body: {
              _tag: 'Series',
              first: {
                _tag: 'OfFunction',
                domain: { _tag: 'Pair', first: { _tag: 'Rational' }, second: { _tag: 'Boolean' } },
                selection: {
                  _tag: 'Pair',
                  first: { _tag: 'First', of: { _tag: 'Whole' } },
                  second: { _tag: 'Second', of: { _tag: 'Whole' } },
                },
              },
              second: {
                _tag: 'Parallel',
                first: { _tag: 'Identity', type: { _tag: 'Unit' } },
                second: { _tag: 'Box', id: 'box-4' },
              },
            },
          },
        },
      }),
    );
  });

  it('refuses a run whose value has no positive denominator', () => {
    expect(
      Exit.isFailure(
        Diagnostics.fromJson(
          JSON.stringify({
            design: 'Accumulator',
            accepted: true,
            refusals: [],
            types: {},
            run: {
              inputs: [],
              outputs: [{ numerator: '1', denominator: '0' }],
              state: { _tag: 'Unit' },
              term: { _tag: 'Identity' },
            },
          }),
        ),
      ),
    ).toBe(true);
  });

  it('refuses a text that is not JSON', () => {
    expect(Exit.isFailure(Diagnostics.fromJson('{"design":'))).toBe(true);
  });

  it('refuses a refusal of a kind the theory does not name', () => {
    expect(
      Exit.isFailure(
        Diagnostics.fromJson(
          '{"design":"Twice","accepted":false,"refusals":[{"kind":"typo","message":"A typo."}],"types":{},"terms":{}}',
        ),
      ),
    ).toBe(true);
  });

  it('refuses a refusal without a message', () => {
    expect(
      Exit.isFailure(
        Diagnostics.fromJson(
          '{"design":"Twice","accepted":false,"refusals":[{"kind":"missingInput","box":"box-1","port":"machine"}],"types":{},"terms":{}}',
        ),
      ),
    ).toBe(true);
  });

  it('refuses diagnostics that do not say whether Lean accepts the design', () => {
    expect(
      Exit.isFailure(
        Diagnostics.fromJson('{"design":"Twice","refusals":[],"types":{},"terms":{}}'),
      ),
    ).toBe(true);
  });

  it('refuses a term without its expression in Effect', () => {
    expect(
      Exit.isFailure(
        Diagnostics.fromJson(
          '{"design":"Twice","accepted":true,"refusals":[],"types":{},"terms":{"box-1":{"lean":"x"}}}',
        ),
      ),
    ).toBe(true);
  });
});
