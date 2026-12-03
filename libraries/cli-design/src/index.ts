/**
 * What a Falkara CLI can be asked to do about a design of the editor.
 *
 * `Export` and `Edit` carry the parts a binary needs to name each command after itself, `Checker` gives the kernel of Lean that `Export` asks for from the build of the checker that the binary ships, and `Edit.SelfHosted` the editor and its checker that `Edit` serves with workerd.
 */
export * as Checker from '#src/Checker';
export * as Edit from '#src/Edit';
export * as Export from '#src/Export';
