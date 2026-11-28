import * as stylex from '@stylexjs/stylex';

/**
 * The colors of a category of the palette, set by a group of the palette, a tile and a box of the category and read by what lies in them, so that a glyph, a summary and a header take the colors of their category without knowing which it is. Unset, they are the neutral colors of the editor, those of the pinned group. StyleX keeps variables in a `.stylex.ts` module of their own.
 */
export const category = stylex.defineVars({
  /** The surface of the group of the category in the palette. */
  surface: stylex.env.color.wash,
  /** The tint a glyph of the category sits on, and the header of a box of it. */
  tint: stylex.env.color.tint,
  /** The ink of a glyph of the category. */
  ink: stylex.env.color.accent,
});
