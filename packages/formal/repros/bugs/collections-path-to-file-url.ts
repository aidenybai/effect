// `Path.toFileUrl` gives the file URL of a path and `Path.fromFileUrl` gives the path back. With the POSIX layer, a path
// whose first segment is one letter and `|` becomes the URL of another file: `/c|/x` gives `file:///c:/x`, which is the
// path `/c:/x`. The URL parser reads `c|` as a Windows drive, and `encodePathChars` doesn't escape the `|`.
// `pathToFileURL` of Node gives `file:///c%7C/x`.
import * as Effect from "effect/Effect"
import * as Path from "effect/Path"
import { pathToFileURL } from "node:url"

const program = Effect.gen(function*() {
  const path = yield* Path.Path
  const file = "/c|/x"
  const url = yield* path.toFileUrl(file)
  const back = yield* path.fromFileUrl(url)
  console.log({ file, url: url.href, node: pathToFileURL(file, { windows: false }).href, back })
  if (back !== file) {
    console.log("BUG: the URL of a file is the URL of another file")
    process.exitCode = 1
  }
})

Effect.runSync(Effect.provide(program, Path.layer))
