import { Clipboard } from '@effect/platform-browser';
import { Clock, Duration, Effect, Exit, Layer, Option, Schema, Stream } from 'effect';
import { FetchHttpClient } from 'effect/http';
import { Component, Head, Subscription } from 'effect/ui';
import { HtmlSubscription } from 'effect/ui/html';

import { boxUpdate } from '#src/BoxUpdate';
import { canvasUpdate } from '#src/CanvasUpdate';
import { Capabilities } from '#src/Capabilities';
import { CheckDesign, checkUpdate, ExportProgram } from '#src/CheckUpdate';
import * as Design from '#src/Design';
import {
  EditorDef,
  EditorMessage,
  isDirty,
  isRunOffered,
  isStarting,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import { view } from '#src/EditorView';
import { CopyDesign, fileUpdate } from '#src/FileUpdate';
import * as Geometry from '#src/Geometry';
import { inspectorUpdate } from '#src/InspectorUpdate';
import { inspectorHeightOf } from '#src/InspectorView';
import { menuUpdate } from '#src/MenuUpdate';
import { navigationUpdate } from '#src/NavigationUpdate';
import { outlineUpdate } from '#src/OutlineUpdate';
import * as Palette from '#src/Palette';
import { paletteUpdate } from '#src/PaletteUpdate';
import { propertiesUpdate } from '#src/PropertiesUpdate';
import { Repositories } from '#src/Repositories';
import { KeptJson, keep } from '#src/Session';
import { sourceLayer, sourceUpdate } from '#src/SourceUpdate';
import { rollDuration, Stars } from '#src/Stars';
import { localStorage } from '#src/Storage';
import { toastUpdate } from '#src/ToastUpdate';
import { wireUpdate } from '#src/WireUpdate';

/**
 * The editor without the Layers it provides itself, for a test that provides its own. The palette is searched and its groups opened and closed, and a primitive is pinned to its first group; a primitive chosen in the palette places a box of it on the canvas, and one dragged from the palette places it where it is released, the box following the pointer as one moved does; a box is selected by a click, by focus or from the inspector, moved by dragging its header, drawn to the grid as it follows the pointer, or on the grid by the arrow keys, and deleted by Delete or from the inspector; a wire is drawn by dragging from an output port to an input port of another box, or by choosing the one and then the other, as the keyboard does, is refused where the types of the design with it do not unify, and is selected by a click or from the inspector and removed by Delete or from the inspector. A design file is opened from the inspector, in place of the design on the canvas, when it holds a design the editor could have made. The design is checked by Lean, or checked and run, from the bar over the canvas, and what Lean refuses is marked on the canvas and said in the inspector until the design changes. The view is panned by dragging the canvas or by the arrow keys on it, and zoomed by its buttons, by keys and by a pinch. Everything it holds beyond the design is what the person is doing at the moment.
 */
export const EditorNoDeps = EditorDef.make({
  init: () => ({
    design: Design.empty,
    placed: 0,
    selected: null,
    also: [],
    connecting: null,
    dragging: null,
    guides: [],
    marquee: null,
    cursor: null,
    spaceHeld: false,
    hoveredWire: null,
    quickAdd: null,
    menu: null,
    zoomMenu: false,
    renaming: null,
    clipboard: null,
    toasts: [],
    toastCount: 0,
    problem: null,
    gliding: false,
    drawing: null,
    dragged: false,
    placing: null,
    mode: 'signals',
    search: '',
    collapsed: [],
    pinned: [],
    active: null,
    paletteWidth: Geometry.paletteWidths.initial,
    rail: false,
    resizing: null,
    panel: null,
    inserted: null,
    history: { past: [], future: [] },
    edit: null,
    view: { x: 0, y: 0, zoom: 1 },
    panning: null,
    file: null,
    fileMenu: false,
    exporting: false,
    dialog: null,
    packageDraft: null,
    expanded: [],
    outlineActive: null,
    outlineFilter: '',
    highlighted: null,
    draft: null,
    inspectorWidth: Geometry.inspectorWidths.initial,
    inspectorFolded: false,
    inspectorHeight: null,
    windowFolded: { palette: false, inspector: false },
    started: false,
    sources: [],
    connections: [],
    signingIn: null,
    viewport: null,
    restored: false,
    sourceMenu: null,
    picker: null,
    recent: [],
    resizingInspector: null,
    refused: null,
    check: null,
    capabilities: null,
    stars: { count: null, before: null, motion: 'none' },
  }),
  update: {
    ...paletteUpdate,
    ...canvasUpdate,
    ...navigationUpdate,
    ...boxUpdate,
    ...wireUpdate,
    ...menuUpdate,
    ...checkUpdate,
    ...toastUpdate,
    ...outlineUpdate,
    ...propertiesUpdate,
    ...inspectorUpdate,
    ...fileUpdate,
    ...sourceUpdate,
    FoundNoSession: ($) => $.evolve({ restored: true }),
    ResizedWindow: ($, viewport) => $.evolve({ viewport }),
    // The session the browser keeps is taken up as the editor starts: its design and its view, unless a box was placed before the browser answered, which the person is working on; and its closed groups and its pins, those the palette still offers, first, before every pin made meanwhile, and the width and the fold of the palette. A box placed next is numbered after the highest number the design gives a box, so that no id is given twice.
    RestoredSession: (
      $,
      {
        design,
        view,
        mode,
        collapsed,
        pinned,
        paletteWidth,
        rail,
        inspectorWidth,
        inspectorFolded,
        file,
        started,
        connections,
        recent,
      },
    ) =>
      $.evolve({
        restored: true,
        connections,
        recent,
        ...($.model.design.boxes.length > 0
          ? {}
          : {
              design,
              view,
              file,
              started: (current) => current || started,
              placed: Math.max(
                0,
                ...design.boxes.map((box) =>
                  /^box-[1-9][0-9]*$/.test(box.id) ? Number(box.id.slice('box-'.length)) : 0,
                ),
              ),
            }),
        mode,
        collapsed: (current) => [...new Set([...collapsed, ...current])],
        pinned: (current) => [
          ...pinned.filter((name) => Option.isSome(Palette.find(name))),
          ...current.filter((name) => !pinned.includes(name)),
        ],
        paletteWidth: Math.min(
          Math.max(paletteWidth, Geometry.paletteWidths.minimum),
          Geometry.paletteWidths.maximum,
        ),
        rail,
        inspectorWidth: Math.min(
          Math.max(inspectorWidth, Geometry.inspectorWidths.minimum),
          Geometry.inspectorWidths.maximum,
        ),
        inspectorFolded,
      }),
  },
  // The keys of the editor are heard on the whole document, wherever focus is: Escape, in a field too, while something is open, being drawn or dragged, or selected; Delete and Backspace, anywhere but in a field, while something is selected; `/` anywhere but in a field and Command-K or Control-K anywhere, which go to the search of the palette; Command-Enter or Control-Enter anywhere, which runs the design, and with Shift checks it, each while the checker offers it; the keys of copy, paste and duplicate anywhere but in a field, while there is something to copy or paste, so that a text selected in the inspector copies as the browser copies it; Space while the pointer is over the canvas, which pans by a press; and the keys that zoom the view anywhere but in a field, with Command or Control too, which the editor takes from the browser's zoom of the page, as the canvas is what they zoom, and Shift with 1 or 2, which fit the view to every box or to the selected ones, on a layout whose digits need Shift too. A key an element has handled, as a box handles Delete, is left alone.
  subscriptions: ({ model }) => [
    HtmlSubscription.shortcuts([
      ...(model.connecting !== null ||
      model.drawing !== null ||
      model.selected !== null ||
      model.placing !== null ||
      model.marquee !== null ||
      model.quickAdd !== null ||
      model.menu !== null ||
      model.zoomMenu ||
      model.fileMenu ||
      model.renaming !== null ||
      model.sourceMenu !== null ||
      isStarting(model)
        ? [{ key: 'Escape', message: EditorMessage.PressedEscape(), whileTyping: true }]
        : []),
      { key: 'o', mod: true, message: EditorMessage.ClickedOpen(), whileTyping: true },
      { key: '?', message: EditorMessage.PressedShortcutsKey() },
      // On the start screen Left and Right answer its question where nothing has focus, choosing the mode before or after the one chosen, as the slider does under focus; a control that has focus keeps them, `src/StartView.ts`. The keys of what is not there are not heard: save, the folds of the panels, the selection and the clipboard, the search of the palette, undo and redo, Check and Run, and the zoom.
      ...(isStarting(model)
        ? [
            {
              key: 'ArrowLeft',
              message: EditorMessage.ChoseMode({ mode: Palette.modeBeside(model.mode, -1) }),
            },
            {
              key: 'ArrowRight',
              message: EditorMessage.ChoseMode({ mode: Palette.modeBeside(model.mode, 1) }),
            },
          ]
        : []),
      ...(isStarting(model)
        ? []
        : [
            { key: 's', mod: true, message: EditorMessage.PressedSave(), whileTyping: true },
            ...['b', 'B'].map((key) => ({
              key,
              mod: true,
              shift: true,
              message: EditorMessage.ToggledInspector(),
            })),
            ...(model.selected === null
              ? []
              : [
                  { key: 'Delete', message: EditorMessage.PressedDelete() },
                  { key: 'Backspace', message: EditorMessage.PressedDelete() },
                ]),
            ...(selectedBoxesOf(model).length === 0
              ? []
              : [
                  { key: 'c', mod: true, message: EditorMessage.PressedCopy() },
                  { key: 'd', mod: true, message: EditorMessage.PressedDuplicate() },
                ]),
            ...(model.clipboard === null
              ? []
              : [{ key: 'v', mod: true, message: EditorMessage.PressedPaste() }]),
            ...(model.design.boxes.length === 0
              ? []
              : [{ key: 'a', mod: true, message: EditorMessage.PressedSelectAll() }]),
            ...(model.cursor === null || model.spaceHeld
              ? []
              : [{ key: ' ', message: EditorMessage.PressedSpace() }]),
            { key: '/', message: EditorMessage.PressedSearchKey() },
            { key: 'k', mod: true, message: EditorMessage.PressedSearchKey(), whileTyping: true },
            { key: 'b', mod: true, shift: false, message: EditorMessage.ToggledRail() },
            { key: 'z', mod: true, shift: true, message: EditorMessage.PressedRedo() },
            { key: 'z', mod: true, shift: false, message: EditorMessage.PressedUndo() },
            { key: 'y', ctrl: true, message: EditorMessage.PressedRedo() },
            ...(model.capabilities?.check === true
              ? [
                  {
                    key: 'Enter',
                    mod: true,
                    shift: true,
                    message: EditorMessage.ClickedCheck(),
                    whileTyping: true,
                  },
                ]
              : []),
            ...(isRunOffered(model)
              ? [
                  {
                    key: 'Enter',
                    mod: true,
                    shift: false,
                    message: EditorMessage.ClickedRun(),
                    whileTyping: true,
                  },
                ]
              : []),
            ...([false, true] as const).flatMap((mod) => [
              { key: '+', mod, message: EditorMessage.PressedZoom({ direction: 'in' }) },
              { key: '=', mod, message: EditorMessage.PressedZoom({ direction: 'in' }) },
              { key: '-', mod, message: EditorMessage.PressedZoom({ direction: 'out' }) },
              { key: '0', mod, message: EditorMessage.PressedZoom({ direction: 'reset' }) },
            ]),
            ...['!', '1'].map((key) => ({
              key,
              shift: true,
              message: EditorMessage.ChoseZoom({ choice: 'fit' }),
            })),
            ...['@', '2'].map((key) => ({
              key,
              shift: true,
              message: EditorMessage.ChoseZoom({ choice: 'selection' }),
            })),
          ]),
    ]),
    // Space let go ends the pan by a press it allows.
    ...(model.spaceHeld
      ? [
          HtmlSubscription.onDocument('keyup', ({ key }) =>
            key === ' ' ? EditorMessage.ReleasedSpace() : undefined,
          ),
        ]
      : []),
    // The rectangle of the canvas panel, as the browser lays it out and as it changes, which places a box chosen in the palette in the middle of the view; and the wheel over it, which the editor takes from the browser, so that the page neither scrolls nor zooms (`EFFECT-UI.md` entry 46). The panel is found in the document as the Subscription starts, after it is drawn.
    Subscription.direct<null, EditorMessage>('canvas', undefined, null, (_, controls) => {
      const panel = globalThis.document.querySelector('section[aria-label="Canvas"]');
      if (panel === null) return () => undefined;
      const observer = new ResizeObserver(() => {
        const rect = panel.getBoundingClientRect();
        controls.emit(
          EditorMessage.ResizedCanvas({
            x: rect.x,
            y: rect.y,
            width: rect.width,
            height: rect.height,
          }),
        );
      });
      // A wheel scrolls by lines or by pages in some browsers, which are written in CSS pixels here, a line as a step of the grid and a page as the panel.
      const wheel = (event: Event) => {
        if (!(event instanceof WheelEvent)) return;
        event.preventDefault();
        const unit =
          event.deltaMode === 1
            ? Geometry.gridStep
            : event.deltaMode === 2
              ? panel.getBoundingClientRect().height
              : 1;
        controls.emit(
          EditorMessage.WheeledCanvas({
            x: event.clientX,
            y: event.clientY,
            dx: event.deltaX * unit,
            dy: event.deltaY * unit,
            zoom: event.ctrlKey || event.metaKey,
          }),
        );
      };
      observer.observe(panel);
      panel.addEventListener('wheel', wheel, { passive: false });
      return () => {
        observer.disconnect();
        panel.removeEventListener('wheel', wheel);
      };
    }),
    // The height of the inspector as the view in sight would have it, which it takes, moving to it, and which the row of the clusters and the notifications keep clear of: the header of the file and what the view in sight holds, `inspectorHeightOf`, or the rail as it is drawn while the inspector is folded. Every part is measured as it is when anything of it changes, a view drawn anew for a selection, a view hidden or shown, or what a view holds growing or shrinking, as a section opens, so that the height goes straight from the view before to the view after. The inspector is found in the document as the Subscription starts, after it is drawn, and found anew as it folds or unfolds.
    Subscription.direct<null, EditorMessage>(
      'inspector',
      [model.inspectorFolded],
      null,
      (_, controls) => {
        const aside = globalThis.document.querySelector('aside[aria-label="Inspector"]');
        if (aside === null) return () => undefined;
        const heightOf = (element: Element | null) =>
          element === null ? 0 : element.getBoundingClientRect().height;
        let last = -1;
        const measure = () => {
          const height = aside.querySelector('[data-inspector-header]')
            ? inspectorHeightOf(
                heightOf(aside.querySelector('[data-inspector-header]')),
                [...aside.querySelectorAll('[data-inspector-content]')].map((content) => ({
                  shown: content.getAttribute('data-inspector-content') === 'shown',
                  height: heightOf(content),
                })),
              )
            : Math.ceil(heightOf(aside));
          if (height === last) return;
          last = height;
          controls.emit(EditorMessage.ResizedInspector({ height }));
        };
        const resizes = new ResizeObserver(measure);
        // Every part present is measured from now on, the parts drawn later as they come.
        const follow = () => {
          resizes.disconnect();
          const parts = aside.querySelector('[data-inspector-header]')
            ? [
                aside.querySelector('[data-inspector-header]'),
                ...aside.querySelectorAll('[data-inspector-content]'),
              ]
            : [aside];
          for (const part of parts) if (part !== null) resizes.observe(part);
          measure();
        };
        const changes = new MutationObserver(follow);
        changes.observe(aside, {
          subtree: true,
          childList: true,
          attributes: true,
          attributeFilter: ['data-inspector-content'],
        });
        follow();
        return () => {
          changes.disconnect();
          resizes.disconnect();
        };
      },
    ),
    // The size of the window, as the browser lays the document out and as it is resized, which the start screen is laid out in; told after the layout, as the panel is, so that the hydrated document is the one the server drew.
    Subscription.direct<null, EditorMessage>('window', undefined, null, (_, controls) => {
      const root = globalThis.document.documentElement;
      const observer = new ResizeObserver(() => {
        controls.emit(
          EditorMessage.ResizedWindow({ width: root.clientWidth, height: root.clientHeight }),
        );
      });
      observer.observe(root);
      return () => {
        observer.disconnect();
      };
    }),
    // Once the session is read, the root of the document says whether the start screen shows, `data-view`, as the inline script of index.html says it before the first paint from the session the browser keeps, so that `src/Styles.css` holds the prerendered document to it until the editor has read the session too, and agrees with the editor from then on.
    ...(model.restored
      ? [
          Subscription.make('view', [isStarting(model) ? 'start' : 'editor'], ([shown]) =>
            Stream.fromEffect(
              Effect.sync(() => {
                globalThis.document.documentElement.dataset['view'] = shown;
              }),
            ).pipe(Stream.drain),
          ),
        ]
      : []),
    // Every notification of a success goes by itself once it has stayed its time, which the pointer resting on it holds and leaving it lets go on from where it was held: the clock tells when it is shown or let go, and when it is held, which takes the time between off what is left.
    ...model.toasts
      .filter((toast) => toast.kind === 'success')
      .map((toast) =>
        toast.paused
          ? Subscription.make(`held:${toast.id}`, [toast.id], ([id]) =>
              Stream.fromEffect(
                Clock.currentTimeMillis.pipe(
                  Effect.map((at) => EditorMessage.HeldToast({ id, at })),
                ),
              ),
            )
          : Subscription.make(`toast:${toast.id}`, [toast.id, toast.remaining], ([id, remaining]) =>
              Stream.fromEffect(
                Clock.currentTimeMillis.pipe(
                  Effect.map((at) => EditorMessage.ShowedToast({ id, at })),
                ),
              ).pipe(
                Stream.concat(
                  Stream.fromEffect(
                    Effect.sleep(Duration.millis(remaining)).pipe(
                      Effect.as(EditorMessage.ExpiredToast({ id })),
                    ),
                  ),
                ),
              ),
            ),
      ),
    // What the checker beside the editor offers, asked once as the editor starts, so that Check and Run are offered only where a checker of the image of the palette answers. A Story or a Scene runs no Subscription, so a test gives the answer itself.
    Subscription.make(
      'capabilities',
      Stream.fromEffect(
        Capabilities.use((capabilities) => capabilities.read).pipe(
          Effect.map((offer) =>
            EditorMessage.AnsweredCapabilities({ offer: Option.getOrNull(offer) }),
          ),
        ),
      ),
    ),
    // The providers of repositories the editor offers, asked once as the editor starts, so that a source is shown only where it can connect. A Story or a Scene runs no Subscription, so a test gives the answer itself.
    Subscription.make(
      'sources',
      Stream.fromEffect(
        Repositories.use((repositories) =>
          Effect.succeed(EditorMessage.AnsweredSources({ providers: repositories.offered })),
        ),
      ),
    ),
    // The count of the stars of the repository on GitHub while the start screen shows it, as `Stars` keeps it current, each with whether the person asks for less motion as it comes, so that the first paint never waits on it; and the end of a roll, once it has played. A Story or a Scene runs no Subscription, so a test gives the answer itself.
    ...(isStarting(model)
      ? [
          Subscription.make(
            'stars',
            Stream.unwrap(Stars.use((stars) => Effect.succeed(stars.readings))).pipe(
              Stream.map(({ count, kept }) =>
                EditorMessage.AnsweredStars({
                  count,
                  kept,
                  still: globalThis.matchMedia('(prefers-reduced-motion: reduce)').matches,
                }),
              ),
            ),
          ),
        ]
      : []),
    ...(model.stars.motion === 'roll'
      ? [
          Subscription.make('rolled', [model.stars.count], () =>
            Stream.fromEffect(
              Effect.sleep(Duration.millis(rollDuration)).pipe(
                Effect.as(EditorMessage.RolledStars()),
              ),
            ),
          ),
        ]
      : []),
    // The session as the browser keeps it, keyed on its text, so that every change of the design, the view, the groups, the pins or the palette starts the keeping anew, and the browser keeps the session once it rests.
    ...Exit.match(
      Schema.encodeExit(KeptJson)({
        design: model.design,
        view: model.view,
        mode: model.mode,
        collapsed: model.collapsed,
        pinned: model.pinned,
        paletteWidth: model.paletteWidth,
        rail: model.rail,
        inspectorWidth: model.inspectorWidth,
        inspectorFolded: model.inspectorFolded,
        file: model.file,
        started: model.started,
        connections: model.connections,
        recent: model.recent,
      }),
      {
        onFailure: () => [],
        onSuccess: (json) => [
          Subscription.make('keep', [json], ([kept]) =>
            Stream.fromEffect(keep(kept)).pipe(Stream.drain),
          ),
        ],
      },
    ),
  ],
  view,
  // The title of the window names the design file, marked while the design has changes the file does not keep, and the application.
  head: ({ model }) => [
    Head.title(
      `${isDirty(model) ? '● ' : ''}${model.file?.name ?? 'Untitled design'} — Falkara Workspace`,
    ),
  ],
});

/** The repositories of the providers: mocked in development, so that every state of the sources and the picker can be tried, and none in the build, as no provider is registered yet, so that the deployed editor offers the file alone and no control without effect. */
const repositories = import.meta.env.DEV ? Repositories.layerMock : Repositories.layerNone;

/** The editor with what it provides itself: the Command that copies the design file, over the clipboard of the browser, the Commands that check the design and export its program, what the checker offers and the stars of the repository, over the fetch of the browser, the Commands of the sources and what providers they offer, over `repositories`, and the local storage of the browser, which keeps the session. */
export const Editor = EditorNoDeps.pipe(
  Component.provide(
    Layer.mergeAll(
      CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
      Layer.mergeAll(CheckDesign.layer, ExportProgram.layer, Capabilities.layer, Stars.layer).pipe(
        Layer.provide(FetchHttpClient.layer),
      ),
      sourceLayer.pipe(Layer.provideMerge(repositories)),
      localStorage,
    ),
  ),
);
