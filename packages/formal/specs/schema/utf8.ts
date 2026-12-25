/**
 * A UTF-8 `TextDecoder` and `TextEncoder` in plain TypeScript. tla-ts can't run those of the
 * host, see `repros/gaps/schema-text-decoder.tla.ts`. Import this file before
 * the module that decodes.
 *
 * It follows the decoder of the Encoding Standard, one byte at a time.
 */
interface Options {
  readonly fatal?: boolean
  readonly ignoreBOM?: boolean
}

class Utf8Decoder {
  readonly encoding = "utf-8"
  readonly fatal: boolean
  readonly ignoreBOM: boolean
  private needed = 0
  private lower = 0x80
  private upper = 0xbf
  private codePoint = 0
  private isStart = true

  constructor(_encoding?: string, options?: Options) {
    this.fatal = options?.fatal === true
    this.ignoreBOM = options?.ignoreBOM === true
  }

  decode(bytes?: Uint8Array, options?: { readonly stream?: boolean }): string {
    let text = ""
    const emit = (codePoint: number) => {
      const isBom = this.isStart && !this.ignoreBOM && codePoint === 0xfeff
      this.isStart = false
      if (!isBom) text += String.fromCodePoint(codePoint)
    }
    const replace = () => {
      this.needed = 0
      this.lower = 0x80
      this.upper = 0xbf
      if (this.fatal) {
        this.isStart = true
        throw new TypeError("The encoded data was not valid for encoding utf-8")
      }
      emit(0xfffd)
    }
    const input = bytes ?? new Uint8Array(0)
    for (let index = 0; index < input.length; index++) {
      const byte = input[index]
      if (this.needed > 0) {
        if (byte < this.lower || byte > this.upper) {
          replace()
          index--
          continue
        }
        this.lower = 0x80
        this.upper = 0xbf
        this.codePoint = this.codePoint * 64 + (byte - 0x80)
        this.needed--
        if (this.needed === 0) emit(this.codePoint)
      } else if (byte < 0x80) {
        emit(byte)
      } else if (byte >= 0xc2 && byte <= 0xdf) {
        this.needed = 1
        this.codePoint = byte - 0xc0
      } else if (byte >= 0xe0 && byte <= 0xef) {
        this.needed = 2
        this.codePoint = byte - 0xe0
        if (byte === 0xe0) this.lower = 0xa0
        if (byte === 0xed) this.upper = 0x9f
      } else if (byte >= 0xf0 && byte <= 0xf4) {
        this.needed = 3
        this.codePoint = byte - 0xf0
        if (byte === 0xf0) this.lower = 0x90
        if (byte === 0xf4) this.upper = 0x8f
      } else {
        replace()
      }
    }
    if (options?.stream !== true) {
      if (this.needed > 0) replace()
      this.isStart = true
    }
    return text
  }
}

;(globalThis as any).TextDecoder = Utf8Decoder

/** The bytes of the first code point of `text` from `index` on. A lone surrogate becomes U+FFFD. */
const encodeAt = (text: string, index: number): ReadonlyArray<number> => {
  const codePoint = text.codePointAt(index)!
  if (codePoint < 0x80) return [codePoint]
  if (codePoint < 0x800) return [0xc0 | (codePoint >> 6), 0x80 | (codePoint & 0x3f)]
  if (codePoint >= 0xd800 && codePoint <= 0xdfff) return [0xef, 0xbf, 0xbd]
  if (codePoint < 0x10000) {
    return [0xe0 | (codePoint >> 12), 0x80 | ((codePoint >> 6) & 0x3f), 0x80 | (codePoint & 0x3f)]
  }
  return [
    0xf0 | (codePoint >> 18),
    0x80 | ((codePoint >> 12) & 0x3f),
    0x80 | ((codePoint >> 6) & 0x3f),
    0x80 | (codePoint & 0x3f)
  ]
}

class Utf8Encoder {
  readonly encoding = "utf-8"

  encode(text: string = ""): Uint8Array {
    const bytes: Array<number> = []
    for (let index = 0; index < text.length; index++) {
      const next = encodeAt(text, index)
      bytes.push(...next)
      if (next.length === 4) index++
    }
    return new Uint8Array(bytes)
  }

  /** Stops before a code point that doesn't fit. */
  encodeInto(text: string, target: Uint8Array): { readonly read: number; readonly written: number } {
    let read = 0
    let written = 0
    while (read < text.length) {
      const next = encodeAt(text, read)
      if (written + next.length > target.length) break
      for (const byte of next) target[written++] = byte
      read += next.length === 4 ? 2 : 1
    }
    return { read, written }
  }
}

globalThis.TextEncoder = Utf8Encoder as any
