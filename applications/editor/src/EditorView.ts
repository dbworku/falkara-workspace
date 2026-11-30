import * as stylex from '@stylexjs/stylex';

import { stage } from '#src/CanvasView';
import { EditorDef, EditorMessage } from '#src/EditorDefinition';
import { dialogs, fileMenu } from '#src/FileView';
import * as Geometry from '#src/Geometry';
import { inspector } from '#src/InspectorView';
import { palette } from '#src/PaletteView';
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
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: 'system-ui, sans-serif',
    fontSize: stylex.env.fontSize.body,
    lineHeight: stylex.env.lineHeight,
  },
  // The widths of the palette and of the inspector as the person set them, which the grid of the panels reads.
  widths: (palette: string, inspector: string) => ({
    [layout.paletteWidth]: palette,
    [layout.inspectorWidth]: inspector,
  }),
});

/** The editor as it is drawn: the palette, the canvas and the inspector, in the order they are read and reached by keyboard, the whole height of the window theirs, with the menu of the file and the dialogs over them. */
export const view = EditorDef.view((h, model) =>
  styled(
    h.main
      .dropTarget({ accepts: ['Files'], dropEffect: 'copy' })
      .on('drop', ({ files }) => EditorMessage.DroppedFiles({ files })),
    styles.editor,
    styles.widths(
      `${model.rail ? Geometry.railWidth : model.paletteWidth}px`,
      `${model.inspectorFolded ? Geometry.railWidth : model.inspectorWidth}px`,
    ),
  ).children(
    palette(h, model),
    stage(h, model),
    inspector(h, model),
    fileMenu(h, model),
    dialogs(h, model),
  ),
);
