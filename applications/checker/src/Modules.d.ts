// The modules the Worker imports besides its code, as the Cloudflare plugin of Alchemy's bundler
// uploads them: a `.wasm` file as a module of WebAssembly that Cloudflare compiles, an `.export`
// file, by the rule of the stack, as a module of data, and the glue that Emscripten writes beside
// the checker.

declare module '*.wasm' {
  const module: WebAssembly.Module;
  export default module;
}

declare module '*.export' {
  const bytes: ArrayBuffer;
  export default bytes;
}

// The ES-module glue of the checker (`-sMODULARIZE -sEXPORT_ES6 -sENVIRONMENT=web`), as far as the
// Worker uses it: `INVOKE_RUN=0` leaves `main` to `callMain`, which returns the code it exits with.
declare module '*/checker.mjs' {
  export interface Checker {
    readonly callMain: (args: ReadonlyArray<string>) => number;
    readonly FS: {
      readonly writeFile: (path: string, data: Uint8Array) => void;
      readonly unlink: (path: string) => void;
    };
  }
  const create: (options: {
    readonly print: (line: string) => void;
    readonly printErr: (line: string) => void;
    readonly instantiateWasm: (
      imports: WebAssembly.Imports,
      receive: (instance: WebAssembly.Instance, module: WebAssembly.Module) => void,
    ) => WebAssembly.Exports;
  }) => Promise<Checker>;
  export default create;
}
