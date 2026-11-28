import * as stylex from '@stylexjs/stylex';

/**
 * The layout of the editor as the person sets it, set by the editor and read by the grid of its panels. StyleX keeps variables in a `.stylex.ts` module of their own.
 */
export const layout = stylex.defineVars({
  /** The width of the palette, which the person drags its edge to, or folds it to its rail. */
  paletteWidth: '256px',
});
