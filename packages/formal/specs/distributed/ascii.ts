/**
 * tla-ts leaves the text decoder of the host out. Effect makes its decoders when its modules load, so a spec has to
 * import this module first. It is enough for a spec whose texts are all ASCII.
 */
export const asciiDecoder = class {
  decode(bytes: Uint8Array) {
    let text = ""
    for (let i = 0; i < bytes.length; i++) text += String.fromCharCode(bytes[i])
    return text
  }
}
Object.defineProperty(globalThis, "TextDecoder", { value: asciiDecoder })
