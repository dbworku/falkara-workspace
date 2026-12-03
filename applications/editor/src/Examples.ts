import { Array, type Option } from 'effect';

import accumulator from '../designs/Accumulator.wiring.json?raw';
import threshold from '../designs/Threshold.wiring.json?raw';
import twice from '../designs/Twice.wiring.json?raw';

/** A design the editor offers to open as it is: the name of its file, its title, what it computes and which boxes it shows, for a person new to the editor, and the text of its file. */
export interface Example {
  readonly name: string;
  readonly title: string;
  readonly description: string;
  readonly text: string;
}

/** The examples, from the simplest: the diagrams of signals of `designs/` that the checks of the theory read, their text the files themselves, so that an example is always a design the checker of production takes. */
export const examples: ReadonlyArray<Example> = [
  {
    name: 'Accumulator.wiring.json',
    title: 'Accumulator',
    description:
      'A running sum: every output adds the input to the output before, through a delay.',
    text: accumulator,
  },
  {
    name: 'Twice.wiring.json',
    title: 'Twice',
    description:
      'A running sum of a running sum, times a constant 2: two adds, each through its own delay, then a multiply.',
    text: twice,
  },
  {
    name: 'Threshold.wiring.json',
    title: 'Threshold',
    description:
      'A running sum that falls back to 0 once it exceeds a constant 5: an add through a delay, a less than and an if.',
    text: threshold,
  },
];

/** The example of the name of a file, if the editor offers one. */
export const named = (name: string): Option.Option<Example> =>
  Array.findFirst(examples, (example) => example.name === name);
