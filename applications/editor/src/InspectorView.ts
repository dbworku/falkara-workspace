import * as stylex from '@stylexjs/stylex';
import { Array, Option } from 'effect';
import { Button } from 'effect/ui/kit';

import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  isDirty,
  isExpert,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import { fileMenuButton } from '#src/FileView';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import { outline } from '#src/OutlineView';
import { back, boxActions, boxProperties, wireProperties } from '#src/PropertiesView';
import { origin } from '#src/SourceView';
import { styled } from '#src/Styled';
import { common, icon, nameOf, placedOf } from '#src/ViewParts';

/** The styles of the inspector. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // The control that unfolds a folded panel, where the fold of the panel lay: at the top of the rail, at the same edge and the same height, so that the pointer does not travel.
  reopen: {
    marginBlockStart: stylex.env.space.oneAndHalf,
  },
  // The inspector holds the header of its file over its views, which scroll on their own, and its edge, so that it lies on the panel itself rather than scrolls; its padding is its views'.
  inspector: {
    position: 'relative',
    display: 'grid',
    gridTemplateRows: 'auto minmax(0, 1fr)',
    padding: 0,
    overflow: 'hidden',
  },
  // The rail the inspector folds to: its button to unfold and the dot of unsaved changes, as narrow as the rail of the palette.
  inspectorRail: {
    display: 'flex',
    flexDirection: 'column',
    alignItems: 'center',
    gap: stylex.env.space.one,
    paddingInline: stylex.env.space.one,
  },
  // The header of the design file: its name, the dot, the menu and the fold in one row, as the bar of the palette lies, holding the menu of the file under it.
  fileHeader: {
    position: 'relative',
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.half,
    minHeight: 32,
    paddingBlock: stylex.env.space.two,
    paddingInline: stylex.env.space.two,
  },
  // The repository the design file came from over its name, both cut short rather than push the controls of the header away.
  fileTitle: {
    display: 'grid',
    minWidth: 0,
  },
  // The name of the design, the title of the inspector, in the serif of names.
  fileName: {
    minWidth: 0,
    marginBlock: 0,
    overflow: 'hidden',
    fontFamily: stylex.env.font.serif,
    fontSize: stylex.env.fontSize.heading,
    fontWeight: 600,
    letterSpacing: '-0.01em',
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
  },
  // The views of the inspector lie on one another in one cell: the outline under, laid out even while hidden, so that it keeps where it was scrolled to, and the view of the selection over it.
  views: {
    display: 'grid',
    minHeight: 0,
  },
  view: {
    gridArea: '1 / 1',
    minHeight: 0,
    overflow: 'auto',
    paddingBlockEnd: stylex.env.space.two,
    paddingInline: stylex.env.space.two,
  },
  hiddenView: {
    visibility: 'hidden',
  },
  // The edge of the inspector lies on its left side.
  leftEdge: {
    insetInlineStart: 0,
    insetInlineEnd: 'auto',
  },
});

/** The header of the inspector, the design file: the repository it was opened from, where it was, the mark of its provider and its full name in quiet mono; its name, untitled while the design has none; a dot while the design has changes no file keeps; the menu of the file; and the fold of the inspector. */
const fileHeader = EditorDef.fragment((h, model: EditorModel) =>
  styled(h.div.key('file'), styles.fileHeader).children(
    styled(h.div, styles.fileTitle).children(
      model.file?.origin === undefined ? [] : [origin(h, model.file.origin)],
      styled(h.h2.attr('title', model.file?.name ?? 'Untitled design'), styles.fileName).children(
        model.file?.name ?? 'Untitled design',
      ),
    ),
    isDirty(model)
      ? [
          styled(
            h.span
              .key('dirty')
              .attrs({ role: 'img', 'aria-label': 'Unsaved changes', title: 'Unsaved changes' }),
            common.dirty,
          ),
        ]
      : [],
    styled(h.span, common.pushEnd),
    fileMenuButton(h, model),
    styled(
      Button(h, { element: h.button.key('fold'), onPress: EditorMessage.ToggledInspector() }).attrs(
        {
          'aria-label': 'Fold the inspector',
          'aria-keyshortcuts': 'Shift+Meta+B Shift+Control+B',
          title: 'Fold the inspector (⇧⌘B)',
        },
      ),
      common.button,
      common.square,
      common.flat,
    ).children(icon(h, Glyph.controls.sidebarRight)),
  ),
);

/** The inspector: the header of the design file, and under it the outline while nothing is selected, or the purpose of the selection, the properties of a box, of a wire, or the actions of several boxes, which slides in over the outline as it is chosen and back out as Escape or the back control goes back; the outline stays laid out under it, hidden, so that it keeps where it was scrolled to. Its edge on its left side widens and narrows it, and it folds to a rail by its button or Shift-Command-B, as the palette does by Command-B. */
export const inspector = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf(model.design, isExpert(model)));
  const selected = model.selected;
  const boxes = selectedBoxesOf(model);
  if (model.inspectorFolded)
    return styled(
      h.aside.attr('aria-label', 'Inspector'),
      common.panel,
      styles.inspectorRail,
    ).children(
      styled(
        Button(h, {
          element: h.button.key('unfold'),
          onPress: EditorMessage.ToggledInspector(),
        }).attrs({
          'aria-label': 'Unfold the inspector',
          'aria-keyshortcuts': 'Shift+Meta+B Shift+Control+B',
          'aria-expanded': 'false',
          title: 'Unfold the inspector (⇧⌘B)',
        }),
        common.button,
        common.square,
        common.flat,
        styles.reopen,
      ).children(icon(h, Glyph.controls.sidebarRight)),
    );
  // The view of the selection, if something is selected: the properties of a box, of a wire, or the actions of several boxes, keyed by what it shows, so that it slides in anew for every selection.
  const selection = Option.orElse(
    boxes.length > 1
      ? Option.some(
          styled(h.div.key('boxes'), styles.view, common.shownView).children(
            back(h),
            styled(h.h2.key('title'), common.title).children(`${boxes.length} boxes selected`),
            styled(h.p.key('names'), common.clamped).children(
              boxes.map((id) => nameOf(placed, id)).join(', '),
            ),
            boxActions(h, boxes.length),
          ),
        )
      : Option.flatMap(
          Option.fromNullishOr(selected?._tag === 'Box' ? selected : undefined),
          (chosen) =>
            Option.map(
              Array.findFirst(placed, ({ box }) => box.id === chosen.id),
              (found) =>
                styled(h.div.key(`box:${found.box.id}`), styles.view, common.shownView).children(
                  ...boxProperties(h, model, found),
                ),
            ),
        ),
    () =>
      Option.flatMap(
        Option.fromNullishOr(selected?._tag === 'Wire' ? selected : undefined),
        (chosen) =>
          Option.map(
            Array.findFirst(
              model.design.wires,
              (wire) => wire.to.box === chosen.to.box && wire.to.port === chosen.to.port,
            ),
            (wire) =>
              styled(
                h.div.key(`wire:${wire.to.box}:${wire.to.port}`),
                styles.view,
                common.shownView,
              ).children(...wireProperties(h, model, wire)),
          ),
      ),
  );
  return styled(h.aside.attr('aria-label', 'Inspector'), common.panel, styles.inspector).children(
    fileHeader(h, model),
    styled(h.div.key('views'), styles.views).children(
      styled(
        h.div
          .key('outline')
          .attrs({ 'aria-hidden': Option.isSome(selection) ? 'true' : undefined }),
        styles.view,
        Option.isSome(selection) ? styles.hiddenView : common.shownView,
      ).children(...outline(h, model)),
      Option.toArray(selection),
    ),
    // The edge of the inspector, on its left side, which a pointer drags and the arrow keys move.
    styled(
      h.div
        .key('edge')
        .attrs({
          role: 'separator',
          tabindex: '0',
          'aria-label': 'Width of the inspector',
          'aria-orientation': 'vertical',
          'aria-valuemin': String(Geometry.inspectorWidths.minimum),
          'aria-valuemax': String(Geometry.inspectorWidths.maximum),
          'aria-valuenow': String(model.inspectorWidth),
        })
        .on(
          'pointerdown',
          ({ button, x }) => (button === 0 ? EditorMessage.PressedInspectorEdge({ x }) : undefined),
          { capturePointer: true },
        )
        .on('pointermove', ({ x }) =>
          model.resizingInspector === null ? undefined : EditorMessage.MovedInspectorEdge({ x }),
        )
        .on('pointerup', EditorMessage.ReleasedInspectorEdge())
        .on('pointercancel', EditorMessage.ReleasedInspectorEdge())
        .on(
          'keydown',
          ({ key }) =>
            key === 'ArrowLeft' || key === 'ArrowRight'
              ? EditorMessage.PressedInspectorEdgeArrow({ key })
              : undefined,
          { preventDefault: true },
        ),
      common.edge,
      styles.leftEdge,
      model.resizingInspector !== null && common.edgeActive,
    ),
  );
});
