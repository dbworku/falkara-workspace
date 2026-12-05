import * as stylex from '@stylexjs/stylex';

/** The marker of a card of the start screen, which its illustration, its wires and its action read the pointer and the keyboard's focus on, so that they move while the card is pointed at or focused, without knowing of either. StyleX keeps markers in a `.stylex.ts` module of their own. */
export const cardMarker = stylex.defineMarker();

/** The marker of a segment of the slider of the mode on the start screen, which its name reads the pointer on, so that the name of a segment not chosen rises to ink under the pointer while its glyph and its second line stay as they are. */
export const segmentMarker = stylex.defineMarker();

/** The marker of the link to the repository beside the wordmark, which its star reads the pointer on, so that the star fills while the link is pointed at. */
export const repositoryMarker = stylex.defineMarker();
