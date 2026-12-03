import { Effect } from 'effect';

/**
 * Greets a person by name.
 *
 * @param name The name of the person.
 */
export const greet = (name: string): Effect.Effect<string> => Effect.succeed(`Hello, ${name}!`);
