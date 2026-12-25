/**
 * A `URL` in plain TypeScript for `http`, `https` and `file` URLs with a plain
 * host. tla-ts can't run the one of the host, see
 * `repros/gaps/collections-host-url.tla.ts`. Import this file before `Schema`.
 *
 * It throws for the other URLs that the host takes, such as ones with a user.
 */
const pattern = /^(?:([a-z][a-z0-9+.-]*):)?(?:\/\/([^/?#]*))?([^?#]*)(\?[^#]*)?(#.*)?$/i

const defaultPorts: Record<string, string> = { http: "80", https: "443", file: "" }

const escape = (text: string, reserved: RegExp) => text.replace(reserved, (part) => encodeURIComponent(part))

const inPath = /[^!-~]+|["<>`{}^]/g
const inQuery = /[^!-~]+|["<>']/g
const inHash = /[^!-~]+|["<>`]/g

const resolvePath = (path: string): string => {
  const out: Array<string> = []
  const parts = path.split("/").slice(1)
  parts.forEach((part, index) => {
    const isLast = index === parts.length - 1
    if (part === "..") out.pop()
    if (part !== "." && part !== "..") out.push(part)
    else if (isLast) out.push("")
  })
  return `/${out.join("/")}`
}

class PlainUrl {
  protocol = ""
  host = ""
  search = ""
  private path = ""
  private fragment = ""

  constructor(input: string | URL, base?: string | URL) {
    const [, scheme, authority, path, search, hash] = pattern.exec(String(input).trim())!
    const parent = scheme === undefined && base !== undefined ? new PlainUrl(base) : undefined
    const name = scheme?.toLowerCase() ?? parent?.protocol.slice(0, -1)
    if (name === undefined || !(name in defaultPorts)) throw new TypeError("Invalid URL")
    this.protocol = `${name}:`
    if (authority === undefined && parent !== undefined) {
      this.host = parent.host
      const folder = parent.pathname.slice(0, parent.pathname.lastIndexOf("/") + 1)
      this.pathname = path === "" ? parent.pathname : path.startsWith("/") ? path : `${folder}${path}`
      this.search = search === undefined && path === "" ? parent.search : escape(search ?? "", inQuery)
    } else {
      const found = /^([a-z0-9._-]*)(?::(\d*))?$/i.exec(authority ?? "")
      if (found === null || (found[1] === "" && name !== "file")) throw new TypeError("Invalid URL")
      const port = found[2] === undefined || found[2] === defaultPorts[name] ? "" : `:${found[2]}`
      this.host = `${found[1].toLowerCase()}${port}`
      this.pathname = path
      this.search = escape(search ?? "", inQuery)
    }
    if (this.search === "?") this.search = ""
    this.hash = hash ?? ""
    if (hash === "#") this.fragment = hash
  }

  static canParse(input: string, base?: string): boolean {
    try {
      return new PlainUrl(input, base).href !== ""
    } catch {
      return false
    }
  }

  get pathname(): string {
    return this.path
  }

  set pathname(path: string) {
    this.path = resolvePath(escape(path.startsWith("/") ? path : `/${path}`, inPath))
  }

  get hash(): string {
    return this.fragment === "#" ? "" : this.fragment
  }

  set hash(hash: string) {
    const text = hash.startsWith("#") ? hash.slice(1) : hash
    this.fragment = text === "" ? "" : `#${escape(text, inHash)}`
  }

  get hostname(): string {
    return this.host.split(":")[0]
  }

  get port(): string {
    return this.host.split(":")[1] ?? ""
  }

  get origin(): string {
    return this.protocol === "file:" ? "null" : `${this.protocol}//${this.host}`
  }

  get username(): string {
    return ""
  }

  get password(): string {
    return ""
  }

  get href(): string {
    return `${this.protocol}//${this.host}${this.path}${this.search}${this.fragment}`
  }

  toString(): string {
    return this.href
  }

  toJSON(): string {
    return this.href
  }
}

globalThis.URL = PlainUrl as any
