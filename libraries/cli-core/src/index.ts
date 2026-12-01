/**
 * What every Falkara binary is built on: the services a run happens against,
 * and the wiring that turns a command tree into the process itself.
 *
 * No commands: this package answers questions about the environment a run
 * happens in — what the terminal permits, where state lives, what may be
 * reported and to whom — and knows nothing about what any of them are for.
 * Commands live in the packages named after the domain they serve, and depend
 * on this one.
 */
export * as Ask from '#src/Ask';
export * as Binary from '#src/Binary';
export * as Consent from '#src/Consent';
export * as Files from '#src/Files';
export * as Tracing from '#src/Tracing';
export * as Ui from '#src/Ui';
