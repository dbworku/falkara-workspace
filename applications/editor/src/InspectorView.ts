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
    marginBlockStart: 0,
  },
  // The inspector holds the header of its file over its views, and its edge, so that it lies on the panel itself rather than scrolls; its padding is its views'. It is only as tall as what it holds, `inspectorHeight` as the browser measures it, up to the bottom margin of the window, past which its views scroll inside it, and its height moves in 150 milliseconds as what it holds grows or shrinks, at once where the person asks for less motion; until it is measured it takes the height of what it holds as it is.
  inspector: {
    position: 'relative',
    display: 'flex',
    flexDirection: 'column',
    flexGrow: 0,
    flexShrink: 1,
    maxHeight: '100%',
    padding: 0,
    transitionDuration: { default: '150ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    transitionProperty: 'height',
    transitionTimingFunction: 'ease-out',
  },
  inspectorHeight: (height: number) => ({
    height,
  }),
  // The rail the inspector folds to: a floating rail as the panel is, at its top right, as narrow as the rail of the palette and only as tall as its button to unfold.
  inspectorRail: {
    display: 'flex',
    flexDirection: 'column',
    alignItems: 'center',
    gap: stylex.env.space.one,
    paddingBlock: stylex.env.space.two,
    paddingInline: stylex.env.space.one,
  },
  // The header of the design file: its name, the dot, the menu and the fold in one row, as the bar of the palette lies, holding the menu of the file under it.
  fileHeader: {
    position: 'relative',
    display: 'flex',
    flexShrink: 0,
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
  // The views of the inspector lie on one another in one cell: the outline under, laid out even while hidden, so that it keeps where it was scrolled to, and the view of the selection over it. Each scrolls what it holds inside it, whose own height, `data-inspector-content`, is what the inspector measures to be as tall as the view shown.
  views: {
    display: 'grid',
    flexGrow: 1,
    flexShrink: 1,
    minHeight: 0,
  },
  view: {
    gridArea: '1 / 1',
    minHeight: 0,
    overflow: 'auto',
  },
  content: {
    paddingBlockEnd: stylex.env.space.two,
    paddingInline: stylex.env.space.two,
  },
  hiddenView: {
    visibility: 'hidden',
  },
  // A view taller than the room of the window, which scrolls under the header, fading out at its bottom edge to show that there is more.
  overflowing: {
    maskImage: 'linear-gradient(to bottom, black calc(100% - 24px), transparent)',
  },
  // The edge of the inspector lies on its left side.
  leftEdge: {
    insetInlineStart: 0,
    insetInlineEnd: 'auto',
  },
});

/**
 * The height the inspector takes, which the browser measures: its header and the view in sight, `data-inspector-content="shown"`, each at its own height however much the inspector shows of it, rounded up to a whole pixel so that a fraction never leaves a scrollbar. The outline laid out hidden under a selection, which keeps where it was scrolled to, has no say.
 *
 * @param header The height of the header.
 * @param contents The height of what each view holds, and whether it is the view in sight.
 */
export const inspectorHeightOf = (
  header: number,
  contents: ReadonlyArray<{ readonly shown: boolean; readonly height: number }>,
): number =>
  Math.ceil(header + contents.reduce((sum, { shown, height }) => (shown ? sum + height : sum), 0));

/** The header of the inspector, the design file: the repository it was opened from, where it was, the mark of its provider and its full name in quiet mono; its name, untitled while the design has none; a dot while the design has changes no file keeps; the menu of the file; and the fold of the inspector. */
const fileHeader = EditorDef.fragment((h, model: EditorModel) =>
  styled(h.div.key('file').attr('data-inspector-header', ''), styles.fileHeader).children(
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
  // Whether the view in sight is taller than the room the window gives the inspector, a margin under its top and over its bottom, so that it scrolls.
  const overflowing =
    model.inspectorHeight !== null &&
    model.panel !== null &&
    model.inspectorHeight > model.panel.height - Geometry.floatMargin * 2;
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
  // What a view holds, in a block of its own height, which the view scrolls and the inspector measures, `shown` for the view in sight.
  const content = (shown: boolean) =>
    styled(h.div.attr('data-inspector-content', shown ? 'shown' : 'hidden'), styles.content);
  // The view of the selection, if something is selected: the properties of a box, of a wire, or the actions of several boxes, keyed by what it shows, so that it slides in anew for every selection.
  const selection = Option.orElse(
    boxes.length > 1
      ? Option.some(
          styled(h.div.key('boxes'), styles.view, common.shownView).children(
            content(true).children(
              back(h),
              styled(h.h2.key('title'), common.title).children(`${boxes.length} boxes selected`),
              styled(h.p.key('names'), common.clamped).children(
                boxes.map((id) => nameOf(placed, id)).join(', '),
              ),
              boxActions(h, boxes.length),
            ),
          ),
        )
      : Option.flatMap(
          Option.fromNullishOr(selected?._tag === 'Box' ? selected : undefined),
          (chosen) =>
            Option.map(
              Array.findFirst(placed, ({ box }) => box.id === chosen.id),
              (found) =>
                styled(h.div.key(`box:${found.box.id}`), styles.view, common.shownView).children(
                  content(true).children(...boxProperties(h, model, found)),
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
              ).children(content(true).children(...wireProperties(h, model, wire))),
          ),
      ),
  );
  return styled(
    h.aside.attr('aria-label', 'Inspector'),
    common.panel,
    styles.inspector,
    model.inspectorHeight !== null && styles.inspectorHeight(model.inspectorHeight),
  ).children(
    fileHeader(h, model),
    styled(h.div.key('views'), styles.views, overflowing && styles.overflowing).children(
      styled(
        h.div
          .key('outline')
          .attrs({ 'aria-hidden': Option.isSome(selection) ? 'true' : undefined }),
        styles.view,
        Option.isSome(selection) ? styles.hiddenView : common.shownView,
      ).children(content(Option.isNone(selection)).children(...outline(h, model))),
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
