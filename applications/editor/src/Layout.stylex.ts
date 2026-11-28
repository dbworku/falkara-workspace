import * as stylex from '@stylexjs/stylex';

/**
 * The layout of the editor as the person sets it, set by the editor and read by the grid of its panels and the grid of the canvas. StyleX keeps variables in a `.stylex.ts` module of their own.
 */
export const layout = stylex.defineVars({
  /** The width of the palette, which the person drags its edge to, or folds it to its rail. */
  paletteWidth: '256px',
  /** The width of the inspector, which the person drags its edge to, or folds it to its rail. */
  inspectorWidth: '320px',
  /** How much of each dot of the grid is drawn, as a percentage, less the further the view zooms out, set by the canvas and read by its grid, whose image StyleX writes once rather than for every zoom. */
  gridShare: '100%',
});
