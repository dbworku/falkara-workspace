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
  // The canvas fills the window, under everything, and the palette and the inspector float over it, so that boxes pan under them. What lies beyond the edges of the window, as the panels do while the start screen shows, is clipped rather than scrolled to.
  editor: {
    position: 'relative',
    boxSizing: 'border-box',
    height: '100%',
    overflow: 'clip',
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: stylex.env.font.sans,
    fontSize: stylex.env.fontSize.body,
    lineHeight: stylex.env.lineHeight,
  },
  // A panel floating over the canvas, 12 pixels off the edges of the window, `Geometry.floatMargin`, which StyleX cannot import, as wide as the person set it, or its rail; the room it stands in takes no pointer, the panel in it does. It slides in from its edge as the start screen is left, and out as it comes back, in 300 milliseconds, and its width moves in 150 as it folds; all at once where the person asks for less motion. Its width never changes with the start screen, so that a design opened from it is fitted to the free canvas as it will be.
  side: {
    position: 'absolute',
    insetBlock: 12,
    zIndex: 3,
    display: 'flex',
    flexDirection: 'column',
    pointerEvents: 'none',
    transitionDuration: {
      default: '300ms, 300ms, 300ms, 150ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'opacity, transform, visibility, width',
    transitionTimingFunction: 'ease-out',
  },
  // A panel whose edge is being dragged follows the pointer at once.
  dragged: {
    transitionProperty: 'opacity, transform, visibility',
  },
  // The palette stands at the left, from the top margin to the bottom one.
  paletteSide: {
    insetInlineStart: 12,
    width: layout.paletteWidth,
  },
  // The inspector stands at the top right, only as tall as what it holds, up to the bottom margin.
  inspectorSide: {
    insetInlineEnd: 12,
    alignItems: 'stretch',
    width: layout.inspectorWidth,
  },
  // The palette while the start screen shows: beyond the left edge, unseen and inert.
  paletteAway: {
    opacity: 0,
    transform: 'translateX(calc(-100% - 12px))',
    visibility: 'hidden',
  },
  // The inspector while the start screen shows: beyond the right edge, unseen and inert.
  inspectorAway: {
    opacity: 0,
    transform: 'translateX(calc(100% + 12px))',
    visibility: 'hidden',
  },
  // The widths of the palette and of the inspector as the person set them, which the grid of the panels reads.
  widths: (palette: string, inspector: string) => ({
    [layout.paletteWidth]: palette,
    [layout.inspectorWidth]: inspector,
  }),
});

/** The editor as it is drawn: the palette, the canvas and the inspector, in the order they are read and reached by keyboard, the canvas filling the window and the two panels floating over it, with the start screen, the menu of the file and the dialogs over them. While the start screen shows, the panels wait beyond their edges, inert and hidden from assistive technology, marked `data-away` so that `src/Styles.css` brings them in before the editor has read a session that holds a design. */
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
    styled(
      h.div.key('palette').attrs(away),
      styles.side,
      styles.paletteSide,
      model.resizing !== null && styles.dragged,
      starting && styles.paletteAway,
    ).children(palette(h, model)),
    stage(h, model),
    styled(
      h.div.key('inspector').attrs(away),
      styles.side,
      styles.inspectorSide,
      model.resizingInspector !== null && styles.dragged,
      starting && styles.inspectorAway,
    ).children(inspector(h, model)),
    start(h, model, !starting),
    fileMenu(h, model),
    dialogs(h, model),
    picker(h, model),
  );
});
