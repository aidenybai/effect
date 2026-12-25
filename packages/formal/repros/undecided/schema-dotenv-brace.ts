// The docs of `ConfigProvider.fromDotEnvContents` say that `expandVariables` expands references like `${VAR}`, and
// that it's "based on the dotenv / dotenv-expand algorithm". A reference without braces takes a `}` after it
// away, too, so `{"port":$PORT}` loses its end. No doc says which text a reference without braces covers.
import { ConfigProvider, Effect } from "effect"

const provider = ConfigProvider.fromDotEnvContents("PORT=80\nJSON={\"port\":$PORT}", { expandVariables: true })
const node = await Effect.runPromise(provider.load(["JSON"]))
const value = node !== undefined && "value" in node ? node.value : undefined
console.log(`JSON is ${value}, not {"port":80}`)
process.exit(value === "{\"port\":80}" ? 0 : 1)
