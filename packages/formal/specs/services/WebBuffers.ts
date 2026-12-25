/**
 * `TextDecoder` of WebGlobals.ts, for an `ArrayBuffer` too, and no `WeakRef`, which tla-ts can't keep in a state:
 * atoms then stay for good. Import it before the modules that need them.
 */
// oxlint-disable-next-line import/no-unassigned-import -- it sets the globals
import "./WebGlobals.ts"

const Decoder = globalThis.TextDecoder

Object.assign(globalThis, {
  WeakRef: undefined,
  TextDecoder: class {
    readonly decoder = new Decoder()
    decode(input: Uint8Array | ArrayBuffer = new Uint8Array(0)) {
      return this.decoder.decode(input instanceof ArrayBuffer ? new Uint8Array(input) : input)
    }
  }
})
