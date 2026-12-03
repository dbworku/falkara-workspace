/**
 * What a Falkara CLI can be asked to do about a design of the editor.
 *
 * `Export` carries the parts a binary needs to name the command after itself, and `Checker` gives the kernel of Lean that the command asks for from the build of the checker that the binary ships.
 */
export * as Checker from '#src/Checker';
export * as Export from '#src/Export';
