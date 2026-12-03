import { Console, Effect } from 'effect';

/**
 * Gives the greeting of a person by name.
 *
 * @param name The name of the person.
 */
export const greeting = (name: string): string => `Hello, ${name}!`;

/**
 * The program of the command, which greets the world.
 */
export const program: Effect.Effect<void> = Console.log(greeting('world'));
