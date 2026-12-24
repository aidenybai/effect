// tla-ts leaves the text decoder of the host out. Effect makes its decoders when its modules load, so a spec imports
// this one first. It is enough for a spec whose texts are all ASCII.
Object.defineProperty(globalThis, "TextDecoder", {
  value: class {
    decode(bytes: Uint8Array) {
      let text = ""
      for (let i = 0; i < bytes.length; i++) text += String.fromCharCode(bytes[i])
      return text
    }
  }
})
