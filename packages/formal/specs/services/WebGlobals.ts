/**
 * The host's `URL`, `URLSearchParams` and `TextDecoder`, which tla-ts can't run, for the texts that the laws
 * use. Import it before the modules that need them. A random test in node found no difference with the real ones.
 */
import * as Str from "effect/String"

const encodeForm = (text: string) =>
  encodeURIComponent(Str.toWellFormed(text)).replace(/%20/g, "+").replace(
    /[!'()~]/g,
    (char) => `%${char.charCodeAt(0).toString(16).toUpperCase()}`
  )

const decodeForm = (text: string) => decodeURIComponent(text.replace(/\+/g, " ").replace(/%(?![0-9A-Fa-f]{2})/g, "%25"))

class SearchParams {
  readonly entries: Array<readonly [string, string]>
  constructor(input: string | ReadonlyArray<readonly [string, string]> = "") {
    this.entries = typeof input === "string"
      ? input.replace(/^\?/, "").split("&").filter((part) => part !== "").map((part) => {
        const index = part.indexOf("=")
        return index === -1
          ? [decodeForm(part), ""] as const
          : [decodeForm(part.slice(0, index)), decodeForm(part.slice(index + 1))] as const
      })
      : [...input]
  }
  [Symbol.iterator]() {
    return this.entries[Symbol.iterator]()
  }
  append(key: string, value: string) {
    this.entries.push([key, value])
  }
  toString() {
    return this.entries.map(([key, value]) => `${encodeForm(key)}=${encodeForm(value)}`).join("&")
  }
}

/** Resolves only absolute paths against a base. */
class Url {
  readonly protocol: string
  readonly host: string
  readonly pathname: string
  readonly search: string
  #hash: string
  constructor(url: string, base?: string) {
    const parts = /^([a-z]+:)\/\/([^/?#]+)([^?#]*)(\?[^#]*)?(#.*)?/.exec(url) ??
      /^()()([^?#]*)(\?[^#]*)?(#.*)?/.exec(url)!
    if (parts[2] === "" && base === undefined) throw new TypeError("Invalid URL")
    const from = parts[2] === "" ? new Url(base!) : { protocol: parts[1], host: parts[2] }
    this.protocol = from.protocol
    this.host = from.host
    this.pathname = parts[3] === "" ? "/" : parts[3]
    this.search = parts[4] ?? ""
    this.#hash = parts[5] ?? ""
  }
  static canParse(url: string) {
    return /^[a-z]+:\/\/([\w.-]+|\[[0-9a-f:.]+\])(:\d{1,4})?(\/|$)/.test(url)
  }
  get hostname() {
    return this.host.replace(/:\d+$/, "")
  }
  get origin() {
    return `${this.protocol}//${this.host}`
  }
  get hash() {
    return this.#hash
  }
  set hash(value: string) {
    this.#hash = value === "" ? "" : `#${value.replace(/^#/, "")}`
  }
  get href() {
    return `${this.origin}${this.pathname}${this.search}${this.#hash}`
  }
}

/** Only for bytes that are UTF-8. */
class Decoder {
  decode(bytes: Uint8Array = new Uint8Array()) {
    return decodeURIComponent(Array.from(bytes, (byte) => `%${byte.toString(16).padStart(2, "0")}`).join(""))
  }
}

/** The host never collects anything, so a response that nobody reads isn't aborted. */
class Registry {
  register() {}
  unregister() {
    return true
  }
}

Object.assign(globalThis, {
  URL: Url,
  URLSearchParams: SearchParams,
  TextDecoder: Decoder,
  FinalizationRegistry: Registry
})

export { SearchParams, Url }
