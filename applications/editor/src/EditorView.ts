import * as stylex from '@stylexjs/stylex';

import { stage } from '#src/CanvasView';
import { EditorDef, EditorMessage, isStarting } from '#src/EditorDefinition';
import { dialogs, fileMenu } from '#src/FileView';
import * as Geometry from '#src/Geometry';
import { inspector } from '#src/InspectorView';
import { palette } from '#src/PaletteView';
import { picker } from '#src/SourceView';
import { start } from '#src/StartView';
import { styled } from '#src/Styled';

// Relative, as StyleX finds variables by the path of the module that defines them.
import { layout } from './Layout.stylex';

/** The styles of the editor as a whole. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // The three panels side by side, the whole height of the window, the palette as wide as the person set it and the canvas taking what the palette and the inspector leave. Below the width at which the canvas would fall under the two panels together, they stack, so that nothing needs scrolling in two directions, as WCAG 2.2 Reflow requires.
  editor: {
    display: 'grid',
    gridTemplateColumns: {
      default: `${layout.paletteWidth} minmax(0, 1fr) ${layout.inspectorWidth}`,
      '@media (max-width: 60rem)': 'minmax(0, 1fr)',
    },
    gridTemplateRows: {
      default: 'minmax(0, 1fr)',
      '@media (max-width: 60rem)': 'auto minmax(24rem, 1fr) auto',
    },
    gap: stylex.env.space.half,
    boxSizing: 'border-box',
    height: '100%',
    // What lies beyond the edges of the window, as the panels do while the start screen shows, is clipped rather than scrolled to.
    overflow: 'clip',
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: stylex.env.font.sans,
    fontSize: stylex.env.fontSize.body,
    lineHeight: stylex.env.lineHeight,
  },
  // A panel at its side of the grid, which slides in from its edge as the start screen is left, and out as it comes back, in 300 milliseconds, at once where the person asks for less motion; its width never changes with it, so that the canvas keeps its size and a design opened from the start screen is fitted to the canvas as it will be.
  side: {
    display: 'grid',
    gridTemplateColumns: 'minmax(0, 1fr)',
    gridTemplateRows: 'minmax(0, 1fr)',
    minWidth: 0,
    minHeight: 0,
    transitionDuration: { default: '300ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    transitionProperty: 'opacity, transform, visibility',
    transitionTimingFunction: 'ease-out',
  },
  // The palette while the start screen shows: beyond the left edge, unseen and inert.
  paletteAway: {
    opacity: 0,
    transform: 'translateX(-100%)',
    visibility: 'hidden',
  },
  // The inspector while the start screen shows: beyond the right edge, unseen and inert.
  inspectorAway: {
    opacity: 0,
    transform: 'translateX(100%)',
    visibility: 'hidden',
  },
  // The widths of the palette and of the inspector as the person set them, which the grid of the panels reads.
  widths: (palette: string, inspector: string) => ({
    [layout.paletteWidth]: palette,
    [layout.inspectorWidth]: inspector,
  }),
});

/** The editor as it is drawn: the palette, the canvas and the inspector, in the order they are read and reached by keyboard, the whole height of the window theirs, with the start screen, the menu of the file and the dialogs over them. While the start screen shows, the panels wait beyond their edges, inert and hidden from assistive technology, marked `data-away` so that `src/Styles.css` brings them in before the editor has read a session that holds a design. */
export const view = EditorDef.view((h, model) => {
  const starting = isStarting(model);
  const away = {
    inert: starting ? '' : undefined,
    'aria-hidden': starting ? ('true' as const) : undefined,
    'data-away': starting ? '' : undefined,
  };
  return styled(
    h.main
      .dropTarget({ accepts: ['Files'], dropEffect: 'copy' })
      .on('drop', ({ files }) => EditorMessage.DroppedFiles({ files })),
    styles.editor,
    styles.widths(
      `${model.rail ? Geometry.railWidth : model.paletteWidth}px`,
      `${model.inspectorFolded ? Geometry.railWidth : model.inspectorWidth}px`,
    ),
  ).children(
    styled(h.div.key('palette').attrs(away), styles.side, starting && styles.paletteAway).children(
      palette(h, model),
    ),
    stage(h, model),
    styled(
      h.div.key('inspector').attrs(away),
      styles.side,
      starting && styles.inspectorAway,
    ).children(inspector(h, model)),
    start(h, model, !starting),
    fileMenu(h, model),
    dialogs(h, model),
    picker(h, model),
  );
});
