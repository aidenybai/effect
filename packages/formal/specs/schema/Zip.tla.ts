// @heap 10000
// @mutant encoding/Zip.ts :: queue.length < DESCRIPTOR_PEEK && !this.ended => queue.length < 12 && !this.ended
// @mutant encoding/Zip.ts :: (wide ? 20 : 12) => (wide ? 16 : 12)
// @mutant encoding/Zip.ts :: seconds >= 0 && seconds <= 0x7fffffff => seconds >= 0
// @mutant internal/inflate.ts :: ((bitBuffer >>> 5) & 31) + 1 => ((bitBuffer >>> 5) & 31)
// oxlint-disable-next-line import/no-unassigned-import -- It must run before the modules that decode.
import "./utf8.ts"
import * as Zip from "effect/encoding/Zip"
import * as Stream from "effect/Stream"
import { check } from "../../src/World.ts"
import { cutAt, every, read, showEntry, write, written } from "./archives.ts"

const ascii = (text: string) => Uint8Array.from(text, (character) => character.charCodeAt(0))
const bytesOf = (hex: string) => Uint8Array.from(hex.match(/../g) ?? [], (byte) => Number.parseInt(byte, 16))
const join = (...parts: ReadonlyArray<Uint8Array>) => new Uint8Array(parts.flatMap((part) => [...part]))

/** Data that Node's zlib compressed, with every kind of deflate block. */
type Deflated = "empty" | "fixed" | "dynamic" | "stored" | "blocks"
const deflated: Record<Deflated, { readonly text: string; readonly data: string; readonly crc: number }> = {
  empty: { text: "", data: "0300", crc: 0 },
  fixed: { text: "abc".repeat(5), data: "4b4c4a4e444200", crc: 0xd3278ca3 },
  dynamic: {
    text: Array.from({ length: 40 }, (_, i) => String.fromCharCode(48 + (i * i * 3 + i * 7) % 20 % (1 + i % 9))).join(
      ""
    ),
    data: "15c8c10900300804b095e229a5fb4f26fe42a0a67d683ca492d4c1cc050b",
    crc: 0x443e894
  },
  stored: { text: "abc", data: "010300fcff616263", crc: 0x352441c2 },
  blocks: { text: "abc".repeat(7), data: "4a4c4a06000000ffff4b4c4a4e444500", crc: 0x2bdabb71 }
}

const little = (value: number, width: number) =>
  Uint8Array.from({ length: width }, (_, index) => Math.floor(value / 256 ** index) % 256)

/** Where a writer puts the sizes: in the header, or after the data with or without a signature and in 4 or 8 bytes. */
type Sizes = "header" | "signed" | "unsigned" | "signed64" | "unsigned64"

const entry = (kind: Deflated, sizes: Sizes, wrongCrc = 0) => {
  const { crc, data, text } = deflated[kind]
  const body = bytesOf(data)
  const sum = crc + wrongCrc
  const wide = sizes.endsWith("64")
  const inHeader = sizes === "header"
  const width = wide ? 8 : 4
  const extra = wide ? join(little(1, 2), little(16, 2), new Uint8Array(16)) : new Uint8Array(0)
  return join(
    little(0x04034b50, 4),
    little(wide ? 45 : 20, 2),
    little(inHeader ? 0 : 8, 2),
    little(8, 2),
    little(0x6000, 2),
    little(0x5821, 2),
    little(inHeader ? sum : 0, 4),
    little(inHeader ? body.length : wide ? 0xffffffff : 0, 4),
    little(inHeader ? text.length : wide ? 0xffffffff : 0, 4),
    little(1, 2),
    little(extra.length, 2),
    ascii("z"),
    extra,
    body,
    inHeader ? new Uint8Array(0) : join(
      sizes.startsWith("signed") ? little(0x08074b50, 4) : new Uint8Array(0),
      little(sum, 4),
      little(body.length, width),
      little(text.length, width)
    )
  )
}

const end = () => written(Zip.encode(), [])

const store = (path: string, text: string) => Zip.file(path, ascii(text), { method: "Store" })
const reads = (chunks: ReadonlyArray<Uint8Array>, skip?: number) => read(Zip.decode(), chunks, skip)

/** Deflated entries of other writers give their bytes, wherever the sizes are and however the archive is cut. */
export const deflatedEntriesAreRead = (kind: Deflated, sizes: Sizes) => {
  const bytes = join(entry(kind, sizes), written(Zip.encode(), [store("a", "PK")]))
  const { entries, error } = reads([bytes])
  check(error === undefined && entries.length === 2, `reading fails with ${error}`)
  const content = [...ascii(deflated[kind].text)].map((byte) => byte.toString(16).padStart(2, "0")).join("")
  check(entries[0].includes("\"path\":\"z\"") && entries[0].endsWith(` ${content}`), `the entry is ${entries[0]}`)
  for (const width of [1, 3, 16, 50]) {
    check(reads(every(bytes, width)).entries.join() === entries.join(), `chunks of ${width} change the entries`)
  }
  check(reads(every(bytes, 9), 0).entries[1] === entries[1], "skipping an entry changes the next one")
}

/** Another checksum fails, and so does each cut of the data. */
export const damagedEntriesFail = (kind: Deflated, sizes: Sizes) => {
  const wrong = reads([join(entry(kind, sizes, 1), end())])
  check(wrong.entries.length === 0 && wrong.error !== undefined, "a wrong checksum is accepted")
  // The first half of the 8-byte sizes of an empty entry reads as its 4-byte sizes, so only the archive fails.
  if (sizes !== "header" && (sizes !== "signed64" || kind === "empty")) return
  const bytes = entry(kind, sizes)
  for (let length = 1; length < bytes.length; length++) {
    const { entries, error } = reads([bytes.slice(0, length)])
    check(
      entries.length === 0 && error !== undefined && error.startsWith("ZipError Truncated"),
      `cut at ${length}: ${error}`
    )
  }
}

type Path = "a" | "é/ü" | "BOM"
const paths: Record<Path, string> = { a: "a", "é/ü": "é/ü", BOM: "\ufeffx" }

type Time = "default" | "odd" | "1970" | "2037" | "2038" | "2107"
// The extended timestamp has whole seconds from 1970 to 2038, and the DOS time has every second one from 1980 to 2107.
const times: Record<Time, Date | undefined> = {
  default: undefined,
  odd: new Date(Date.UTC(2024, 1, 29, 23, 59, 59)),
  "1970": new Date(0),
  "2037": new Date(0x7fffffff * 1000),
  "2038": new Date(0x80000000 * 1000),
  "2107": new Date(Date.UTC(2107, 11, 31, 23, 59, 58))
}

/** Stored entries come back, with their bytes in the header or behind the data. */
export const storedEntriesComeBack = (
  path: Path,
  time: Time,
  type: "file" | "stream" | "directory",
  length: 0 | 1 | 70
) => {
  const content = Uint8Array.from({ length }, (_, index) => (index * 37) % 256)
  const settings = { method: "Store", mtime: times[time], mode: 0o4755 } as const
  const first = type === "file"
    ? Zip.file(paths[path], content, settings)
    : type === "stream"
    ? Zip.fileStream(paths[path], Stream.fromIterable(every(content, 33)), { ...settings, size: length })
    : Zip.directory(paths[path], settings)
  const bytes = written(Zip.encode(), [first, store("b", "last")])
  const { entries, error } = reads([bytes])
  const { mode: _, ...header } = first.header
  const expected = showEntry(header, type === "directory" ? new Uint8Array(0) : content)
  check(error === undefined && entries.length === 2, `reading fails with ${error}`)
  // The mode is only in the central directory, which a streaming reader doesn't use.
  check(entries[0] === expected, `${expected} comes back as ${entries[0]}`)
  check(entries[1].includes("\"path\":\"b\"") && entries[1].endsWith(" 6c617374"), `then comes ${entries[1]}`)
}

/** Every cut of an archive in two gives the same entries. */
export const cutsDontMatter = (part: 0 | 1 | 2 | 3) => {
  const streamed = Zip.fileStream("s", Stream.make(ascii("PK\x07\x08")), { method: "Store", size: 4 })
  const bytes = join(entry("fixed", "signed"), written(Zip.encode(), [streamed, store("é", "x")]))
  const whole = JSON.stringify(reads([bytes]))
  for (let cut = part + 1; cut < bytes.length; cut += 4) {
    check(JSON.stringify(reads(cutAt(bytes, [cut]))) === whole, `a cut at ${cut} changes the entries`)
  }
}

/** A body with another size than its header fails, and so does a path that a reader could take for another one. */
export const badEntriesFail = (size: 0 | 1 | 2 | 3 | 4) => {
  const kind = write(Zip.encode(), [
    Zip.fileStream("a", Stream.fromIterable(every(ascii("abc"), 1)), { method: "Store", size })
  ])
  check(size === 3 ? typeof kind !== "string" : kind === "SizeMismatch", `size ${size} gives ${kind}`)
  for (const path of ["", "/a", "a\\b", "C:a", "a\0", "a/"]) {
    check(write(Zip.encode(), [store(path, "")]) === "InvalidHeader", `the path ${path} is written`)
  }
}

/**
 * The laws only change the counter of fiber ids, so one state covers them.
 *
 * @view
 */
export const view = () => 0
