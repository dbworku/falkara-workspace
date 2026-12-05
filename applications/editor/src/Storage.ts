import * as KeyValueStore from 'effect/persistence/KeyValueStore';

/** The local storage of the browser as the key-value store of Effect, reached afresh by every read and write, where the editor keeps what a person chose for the next visit: the color scheme, the pinned primitives and the last count of the stars of the repository. A browser that blocks the storage of the site throws as soon as the storage is asked for, which the store of Effect would do as it is built, failing the editor as it starts; asked for within each read and write, it fails that read or write alone, as the typed error of the store. */
export const localStorage = KeyValueStore.layerStorage(() => ({
  get length() {
    return globalThis.localStorage.length;
  },
  clear: () => globalThis.localStorage.clear(),
  getItem: (key: string) => globalThis.localStorage.getItem(key),
  key: (index: number) => globalThis.localStorage.key(index),
  removeItem: (key: string) => globalThis.localStorage.removeItem(key),
  setItem: (key: string, value: string) => globalThis.localStorage.setItem(key, value),
}));
