// @heap 10000
// @mutant http/Etag.ts :: ${info.size.toString(16)}-${mtime} => ${info.size.toString(16)}${mtime}
// @mutant http/Mime.ts :: const last = path.replace(/^.*[/\\]/s, "").toLowerCase() => const last = path.toLowerCase()
// oxlint-disable-next-line import/no-unassigned-import -- it has to come before the modules that use the globals
import "./WebGlobals.ts"
import * as Effect from "effect/Effect"
import type * as FileSystem from "effect/FileSystem"
import * as Etag from "effect/http/Etag"
import * as Mime from "effect/http/Mime"
import * as Option from "effect/Option"
import { check, World } from "../../src/World.ts"

/** The laws have no state, but the last match of a regular expression (`RegExp.$1`) counts as one. @view */
export const view = () => 0

const world = new World()
const strong = world.sync(Effect.provide(Etag.Generator, Etag.layer))
const weak = world.sync(Effect.provide(Etag.Generator, Etag.layerWeak))

type Size = 0 | 1 | 16 | 17
type Time = 0 | 1 | 17 | 273

const info = (size: number, time: number) =>
  ({ size: BigInt(size), mtime: Option.some(new Date(time)) }) as unknown as FileSystem.File.Info

/** Two versions of a file have one tag only when their size and time are the same. */
export const tagsAreDistinct = (sizeA: Size, timeA: Time, sizeB: Size, timeB: Time) => {
  const a = world.sync(strong.fromFileInfo(info(sizeA, timeA)))
  const b = world.sync(strong.fromFileInfo(info(sizeB, timeB)))
  check((Etag.toString(a) === Etag.toString(b)) === (sizeA === sizeB && timeA === timeB), "the tags")
}

/** A tag from the file system and one from a web file agree, and the weak one only adds `W/`. */
export const tagsAgree = (size: Size, time: Time) => {
  const file = { size, lastModified: time } as unknown as Parameters<typeof strong.fromFileWeb>[0]
  const text = Etag.toString(world.sync(strong.fromFileInfo(info(size, time))))
  check(/^"[^"]*"$/.test(text), text)
  check(Etag.toString(world.sync(strong.fromFileWeb(file))) === text, "a web file")
  check(Etag.toString(world.sync(weak.fromFileInfo(info(size, time)))) === `W/${text}`, "the weak tag")
}

type Folder = "" | "/" | "a.png/" | "C:\\x\\"
type Name = "html" | "file.html" | "file.tar.HTML" | ".html" | "file." | "file" | "file.unknown"

/** Only the last extension of the last part of a path counts. */
export const findsTypes = (folder: Folder, name: Name) => {
  const type = Option.getOrUndefined(Mime.getType(folder + name))
  const isKnown = name === "file.html" || name === "file.tar.HTML" ||
    (folder === "" && name !== ".html" ? name === "html" : false)
  check(
    type === (isKnown || (folder === "" && name === ".html") ? "text/html" : undefined),
    `${folder}${name}: ${type}`
  )
}

/** Parameters and case of a type don't matter, and its extension has it as type again. */
export const typesRoundTrip = (type: "text/html" | "image/png" | "text/javascript" | "application/json") => {
  const extension = Option.getOrThrow(Mime.getExtension(`${type.toUpperCase()}; charset=utf-8`))
  check(Option.getOrThrow(Mime.getType(`a.${extension}`)) === type, extension)
  check(Option.getOrThrow(Mime.getAllExtensions(type)).has(extension), "getAllExtensions")
}
