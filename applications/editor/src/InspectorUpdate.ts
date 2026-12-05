import { EditorDef } from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';

/** The update of the inspector: its edge dragged or moved by the arrow keys, and its fold. */
export const inspectorUpdate = {
  // The edge of the inspector follows the pointer from where it pressed, the inspector widening as the edge goes left, between the narrowest and the widest the inspector is.
  PressedInspectorEdge: EditorDef.update('PressedInspectorEdge', ($, { x }) =>
    $.evolve({ resizingInspector: { pointer: x, from: $.model.inspectorWidth } }),
  ),
  MovedInspectorEdge: EditorDef.update('MovedInspectorEdge', ($, { x }) =>
    $.model.resizingInspector === null
      ? $.model
      : $.evolve({
          inspectorWidth: Math.min(
            Math.max(
              $.model.resizingInspector.from - (x - $.model.resizingInspector.pointer),
              Geometry.inspectorWidths.minimum,
            ),
            Geometry.inspectorWidths.maximum,
          ),
        }),
  ),
  ReleasedInspectorEdge: EditorDef.update('ReleasedInspectorEdge', ($) =>
    $.evolve({ resizingInspector: null }),
  ),
  PressedInspectorEdgeArrow: EditorDef.update('PressedInspectorEdgeArrow', ($, { key }) =>
    key === 'ArrowLeft' || key === 'ArrowRight'
      ? $.evolve({
          inspectorWidth: Math.min(
            Math.max(
              $.model.inspectorWidth + (key === 'ArrowLeft' ? 1 : -1) * Geometry.gridStep,
              Geometry.inspectorWidths.minimum,
            ),
            Geometry.inspectorWidths.maximum,
          ),
        })
      : $.model,
  ),
  ToggledInspector: EditorDef.update('ToggledInspector', ($) =>
    $.evolve({
      inspectorFolded: (folded) => !folded,
      windowFolded: (folded) => ({ ...folded, inspector: false }),
    }),
  ),
};
