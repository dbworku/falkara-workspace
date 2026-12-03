import { undone, withProblem } from '#src/Changes';
import { EditorDef } from '#src/EditorDefinition';

/** The update of the notifications: one dismissed, gone by itself, held and let go by the pointer, shown, and its action taken. */
export const toastUpdate = {
  DismissedToast: EditorDef.update('DismissedToast', ($, { id }) =>
    $.evolve({ toasts: (toasts) => toasts.filter((toast) => toast.id !== id) }),
  ),
  ExpiredToast: EditorDef.update('ExpiredToast', ($, { id }) =>
    $.evolve({
      toasts: (toasts) => toasts.filter((toast) => toast.id !== id || toast.paused),
    }),
  ),
  HoveredToast: EditorDef.update('HoveredToast', ($, { id, paused }) =>
    $.evolve({
      toasts: (toasts) => toasts.map((toast) => (toast.id === id ? { ...toast, paused } : toast)),
    }),
  ),
  ShowedToast: EditorDef.update('ShowedToast', ($, { id, at }) =>
    $.evolve({
      toasts: (toasts) =>
        toasts.map((toast) => (toast.id === id ? { ...toast, shownAt: at } : toast)),
    }),
  ),
  // A notification held keeps what is left of its stay, the time since it was shown or let go taken off, so that it stays only that long once the pointer leaves it.
  HeldToast: EditorDef.update('HeldToast', ($, { id, at }) =>
    $.evolve({
      toasts: (toasts) =>
        toasts.map((toast) =>
          toast.id === id && toast.shownAt !== null
            ? {
                ...toast,
                remaining: Math.max(toast.remaining - (at - toast.shownAt), 0),
                shownAt: null,
              }
            : toast,
        ),
    }),
  ),
  // The action of a notification of the problems of a check steps to the first of them, that of a change undoes it as undo does, and the notification goes.
  ClickedToastAction: EditorDef.update('ClickedToastAction', ($, { id }) => {
    const toasts = $.model.toasts.filter((toast) => toast.id !== id);
    return $.model.toasts.some((toast) => toast.id === id && toast.action === 'undo')
      ? undone({ ...$.model, toasts })
      : withProblem({ ...$.model, problem: null, toasts });
  }),
};
