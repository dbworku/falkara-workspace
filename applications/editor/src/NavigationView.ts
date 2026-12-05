import * as stylex from '@stylexjs/stylex';
import { Button } from 'effect/ui/kit';

import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  frameOf,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import { menu } from '#src/MenuView';
import { styled } from '#src/Styled';
import { common, icon, keysOf } from '#src/ViewParts';

/** The styles of the cluster of the navigation. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // The zoom level is wide enough for every level, so that the cluster does not change its width as the view zooms.
  // The zoom level, measured, in the mono, its figures of one width so that it holds its width as it changes.
  level: {
    minWidth: '4.5em',
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
  },
  // A line between the groups of a cluster.
  divider: {
    alignSelf: 'stretch',
    width: 1,
    marginBlock: stylex.env.space.half,
    marginInline: 2,
    backgroundColor: `color-mix(in oklch, ${stylex.env.color.border} 40%, transparent)`,
  },
  // The zoom menu lies above the cluster, at the start of the zoom level.
  above: {
    position: 'absolute',
    insetBlockEnd: `calc(100% + ${stylex.env.space.one})`,
    insetInlineStart: 0,
  },
});

/** The cluster of the navigation at the start of the free canvas, along its bottom: undo and redo, the clear of the canvas, the zoom out, the zoom level, which opens the menu of the zoom levels above it, the zoom in, and the fit of the view to every box, each with its keys in its title. On a row of the clusters narrower than `Geometry.compactCanvasWidth`, where it would meet the actions, it keeps the zoom level and the fit alone, undo, redo and the steps of the zoom left to their keys, and the clear to the menus. */
export const navigation = EditorDef.fragment((h, model: EditorModel) => {
  const frame = frameOf(model);
  const compact =
    model.panel !== null &&
    model.panel.width - frame.start - frame.barsEnd < Geometry.compactCanvasWidth;
  return styled(h.div.attrs({ role: 'group', 'aria-label': 'Navigation' }), common.cluster)
    .on('pointerdown', () => undefined)
    .on('click', () => undefined)
    .on('dblclick', () => undefined)
    .on('contextmenu', () => undefined)
    .on('keydown', () => undefined)
    .children(
      compact
        ? []
        : (
            [
              [
                'Undo',
                keysOf.undo,
                Glyph.controls.undo,
                model.history.past.length === 0,
                EditorMessage.PressedUndo(),
              ],
              [
                'Redo',
                keysOf.redo,
                Glyph.controls.redo,
                model.history.future.length === 0,
                EditorMessage.PressedRedo(),
              ],
            ] as const
          ).map(([label, keys, glyph, disabled, message]) =>
            styled(
              Button(h, {
                element: h.button.key(label),
                props: { disabled, focusableWhenDisabled: true },
                onPress: message,
              }).attrs({ 'aria-label': label, title: `${label} (${keys})` }),
              common.button,
              common.square,
              common.flat,
              disabled && common.inert,
            ).children(icon(h, glyph)),
          ),
      compact
        ? []
        : [
            styled(
              Button(h, {
                element: h.button.key('clear'),
                props: { disabled: model.design.boxes.length === 0, focusableWhenDisabled: true },
                onPress: EditorMessage.ClickedClear(),
              }).attrs({
                'aria-label': 'Clear canvas',
                title:
                  model.design.boxes.length === 0
                    ? 'Clear canvas: the canvas holds no box'
                    : 'Clear canvas',
              }),
              common.button,
              common.square,
              common.flat,
              model.design.boxes.length === 0 && common.inert,
            ).children(icon(h, Glyph.controls.clearCanvas)),
          ],
      compact
        ? []
        : [
            styled(h.span.key('divider').attr('aria-hidden', 'true'), styles.divider),
            styled(
              Button(h, {
                element: h.button.key('zoom-out'),
                props: {
                  disabled: model.view.zoom <= Geometry.minimumZoom,
                  focusableWhenDisabled: true,
                },
                onPress: EditorMessage.ClickedZoom({ direction: 'out' }),
              }).attrs({ 'aria-label': 'Zoom out', title: `Zoom out (${keysOf.zoomOut})` }),
              common.button,
              common.square,
              common.flat,
            ).children(icon(h, Glyph.controls.zoomOut)),
          ],
      styled(
        Button(h, {
          element: h.button.key('level'),
          onPress: EditorMessage.ClickedZoomLevel(),
        }).attrs({
          'aria-label': `Zoom ${Math.round(model.view.zoom * 100)}%`,
          'aria-haspopup': 'menu',
          'aria-expanded': model.zoomMenu ? 'true' : 'false',
          title: 'Zoom levels',
        }),
        common.button,
        common.square,
        common.flat,
        styles.level,
      ).children(`${Math.round(model.view.zoom * 100)}%`),
      compact
        ? []
        : [
            styled(
              Button(h, {
                element: h.button.key('zoom-in'),
                props: {
                  disabled: model.view.zoom >= Geometry.maximumZoom,
                  focusableWhenDisabled: true,
                },
                onPress: EditorMessage.ClickedZoom({ direction: 'in' }),
              }).attrs({ 'aria-label': 'Zoom in', title: `Zoom in (${keysOf.zoomIn})` }),
              common.button,
              common.square,
              common.flat,
            ).children(icon(h, Glyph.controls.zoomIn)),
          ],
      styled(
        Button(h, {
          element: h.button.key('fit'),
          props: { disabled: model.design.boxes.length === 0, focusableWhenDisabled: true },
          onPress: EditorMessage.ChoseZoom({ choice: 'fit' }),
        }).attrs({ 'aria-label': 'Fit to view', title: `Fit to view (${keysOf.fit})` }),
        common.button,
        common.square,
        common.flat,
        model.design.boxes.length === 0 && common.inert,
      ).children(icon(h, Glyph.controls.fit)),
      model.zoomMenu
        ? [
            menu(
              h,
              'Zoom levels',
              [
                {
                  label: 'Zoom to fit',
                  keys: keysOf.fit,
                  message: EditorMessage.ChoseZoom({ choice: 'fit' }),
                },
                {
                  label: 'Zoom to selection',
                  keys: keysOf.selection,
                  message: EditorMessage.ChoseZoom({ choice: 'selection' }),
                  disabled: selectedBoxesOf(model).length === 0,
                },
                { label: '50%', keys: '', message: EditorMessage.ChoseZoom({ choice: 0.5 }) },
                {
                  label: '100%',
                  keys: keysOf.actual,
                  message: EditorMessage.ChoseZoom({ choice: 1 }),
                },
                { label: '200%', keys: '', message: EditorMessage.ChoseZoom({ choice: 2 }) },
              ],
              styles.above,
            ),
          ]
        : [],
    );
});
