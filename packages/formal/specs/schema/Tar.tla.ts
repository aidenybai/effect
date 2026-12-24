// @heap 10000
// @mutant encoding/Tar.ts :: this.skip += this.remaining + this.pad => this.skip += this.remaining
// @mutant encoding/Tar.ts :: this.ended ? undefined : NeedInput => undefined
// @mutant encoding/Tar.ts :: if (this.written !== header.size) => if (this.written > header.size)
// @mutant encoding/Tar.ts :: String(rest.length + String(rest.length).length).length => String(rest.length).length
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as Tar from "effect/encoding/Tar"
import * as Stream from "effect/Stream"
import { check } from "../../src/World.ts"
import { cutAt, every, read, showEntry, write, written } from "./archives.ts"

const filled = (length: number) => Uint8Array.from({ length }, (_, index) => index % 7 === 0 ? 0 : 65 + index % 26)

type Path = "ascii" | "accent" | "100" | "101" | "split" | "folder" | "long"
const paths: Record<Path, string> = {
  ascii: "a/b=c",
  accent: "é",
  "100": "x".repeat(100),
  "101": "x".repeat(101),
  split: `${"d".repeat(60)}/${"e".repeat(60)}`,
  folder: `${"d".repeat(154)}/${"e".repeat(99)}`,
  long: `${"d".repeat(155)}/${"e".repeat(100)}`
}

/** The options at the ends of the fields of a header block, and past them. */
type Options = "none" | "fits" | "over" | "times" | "records"
const options: Record<Options, Tar.EntryOptions> = {
  none: {},
  fits: { mode: 0o7777, uid: 0o7777777, gid: 1, uname: "u".repeat(32), gname: "g", mtime: new Date(8589934591_000) },
  over: { mode: 0, uid: 0o10000000, gid: 2 ** 40, uname: "u".repeat(33), gname: "é", mtime: new Date(8589934592_000) },
  times: { mtime: new Date(-1000) },
  records: { pax: { comment: "", "SCHILY.xattr.a": "b\nc=d", ["__proto__"]: "é" } }
}

/** `decode` gives back every header and body that `encode` was given. */
export const entriesComeBack = (
  path: Path,
  option: Options,
  type: "file" | "stream" | "directory" | "symlink" | "hardlink"
) => {
  const content = filled(3)
  const chunks = every(content, 2)
  const settings = options[option]
  const entry = type === "file"
    ? Tar.file(paths[path], content, settings)
    : type === "stream"
    ? Tar.fileStream(paths[path], 3, Stream.fromIterable(chunks), settings)
    : type === "directory"
    ? Tar.directory(paths[path], settings)
    : type === "symlink"
    ? Tar.symlink("link", paths[path], settings)
    : Tar.hardlink("link", paths[path], settings)
  // A stream and a link write the same header as the file, so they only get some of the paths.
  if (type !== "file" && path !== "accent" && path !== "split" && path !== "long") return
  const { entries, error } = read(Tar.decode(), [written(Tar.encode(), [entry])])
  check(error === undefined, `reading fails with ${error}`)
  const body = type === "file" || type === "stream" ? content : new Uint8Array(0)
  const expected = showEntry(entry.header, body)
  check(entries.length === 1 && entries[0] === expected, `${expected} comes back as ${entries.join()}`)
}

type Size = 0 | 1 | 512 | 513
/** The body of any size comes back, and the bytes are whole blocks that end with two blocks of zeros. */
export const sizesComeBack = (first: Size, second: Size, skip: -1 | 0) => {
  const files = [Tar.file("a", filled(first)), Tar.file("b", filled(second))]
  const bytes = written(Tar.encode(), files)
  const blocks = 2 + Math.ceil(first / 512) + Math.ceil(second / 512) + 2
  check(bytes.length === blocks * 512, `the archive has ${bytes.length} bytes`)
  check(bytes.slice(-1024).every((byte) => byte === 0), "the archive doesn't end with zeros")
  const { entries, error } = read(Tar.decode(), [bytes], skip)
  const expected = [filled(first), filled(second)].map((content, index) =>
    showEntry(files[index].header, index === skip ? undefined : content)
  )
  check(error === undefined && entries.join() === expected.join(), `the entries come back as ${entries.join()}`)
}

const sample = () =>
  written(Tar.encode(), [Tar.file("é", filled(5)), Tar.symlink("a", "b"), Tar.file("c", filled(513), { uid: 2 ** 30 })])

/** Every way of cutting the archive in two, or in chunks of one width, gives the same entries. */
export const chunksDontMatter = (part: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7, skip: -1 | 2) => {
  const bytes = sample()
  const whole = JSON.stringify(read(Tar.decode(), [bytes], skip))
  const blocks = bytes.length / 512
  for (let block = part; block < blocks; block += 8) {
    for (const offset of [0, 1, 300]) {
      const cut = block * 512 + offset
      check(
        JSON.stringify(read(Tar.decode(), cutAt(bytes, [cut]), skip)) === whole,
        `a cut at ${cut} changes the entries`
      )
    }
  }
  const width = [7, 64, 100, 511, 512, 513, 1000, 1024][part]
  check(
    JSON.stringify(read(Tar.decode(), every(bytes, width), skip)) === whole,
    `chunks of ${width} change the entries`
  )
}

/** A cut archive fails as truncated and never gives a wrong entry, unless it ends between entries or in the padding at the end. */
export const cutArchivesFail = (block: 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10, offset: 0 | 1 | 5 | 511) => {
  const bytes = sample()
  const whole = read(Tar.decode(), [bytes])
  const end = block * 512 + offset
  if (end >= bytes.length) return
  const { entries, error } = read(Tar.decode(), [bytes.slice(0, end)])
  check(entries.every((entry, index) => entry === whole.entries[index]), "a cut changes an entry")
  // The entries start at these blocks: a PAX header, its data, the header and the body.
  const between = [0, 4, 5, 10]
  const isWhole = offset === 0 && between.includes(block)
  check(isWhole === (error === undefined), `cut at ${end}: ${error}`)
  check(error === undefined || error.startsWith("TarError Truncated"), `cut at ${end}: ${error}`)
}

/** One changed byte of a header block is a checksum mismatch, and never another header. */
export const changedHeadersFail = (field: 0 | 100 | 124 | 148 | 156 | 257 | 345 | 500, change: 1 | 2 | 127) => {
  const bytes = written(Tar.encode(), [Tar.file("a", filled(1))])
  bytes[field] = (bytes[field] + change) % 256
  const { error } = read(Tar.decode(), [bytes])
  check(error !== undefined && error.startsWith("TarError InvalidHeader"), `the changed header gives ${error}`)
}

/** A body with another size than its header fails, and so does a header that no archive can hold. */
export const badEntriesFail = (size: 0 | 1 | 2 | 3 | 4) => {
  const kind = write(Tar.encode(), [Tar.fileStream("a", size, Stream.fromIterable(every(filled(3), 1)))])
  check(size === 3 ? typeof kind !== "string" : kind === "SizeMismatch", `size ${size} gives ${kind}`)
  for (const entry of [Tar.file("", "a"), Tar.file("a/", "a"), Tar.file("a\0", "a"), Tar.file("a", "a", { uid: -1 })]) {
    check(write(Tar.encode(), [entry]) === "InvalidHeader", "a bad header is written")
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
