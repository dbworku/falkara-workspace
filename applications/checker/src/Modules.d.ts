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

// The ES-module glue of the checker (`-sMODULARIZE -sEXPORT_ES6 -sENVIRONMENT=web`), as the kernel
// takes it.
declare module '*/checker.mjs' {
  const glue: import('@falkara/kernel').Glue;
  export default glue;
}
