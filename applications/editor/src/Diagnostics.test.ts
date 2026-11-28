import { describe, expect, it } from '@effect/vitest';
import { Exit } from 'effect';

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

  it('refuses a text that is not JSON', () => {
    expect(Exit.isFailure(Diagnostics.fromJson('{"design":'))).toBe(true);
  });

  it('refuses a refusal of a kind the translator does not name', () => {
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
