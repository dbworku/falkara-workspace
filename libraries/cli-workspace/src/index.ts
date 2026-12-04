/**
 * What a Falkara CLI can be asked to do about a Workspace project and its designs.
 *
 * `Create`, `Export` and `Edit` carry the parts a binary needs to name each
 * command after itself: a command's name is baked in when it is built, and
 * only the binary knows what it is installed as. `Checker` gives the kernel of
 * Lean that `Export` asks for from the build of the checker that the binary
 * ships, and `Edit.SelfHosted` the editor and its checker that `Edit` serves
 * with workerd. `Naming`, `Package` and `Template` stay internal.
 */
export * as Checker from '#src/Checker';
export * as Create from '#src/Create';
export * as Edit from '#src/Edit';
export * as Export from '#src/Export';
