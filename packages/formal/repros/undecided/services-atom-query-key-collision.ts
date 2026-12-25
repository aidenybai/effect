// The key under which `AtomRpc` and `AtomHttpApi` hydrate a mutation has the ID of the client service. The key of a
// query doesn't: it is only the tag and the `serializationKey`. Two services with an RPC of the same name and the same
// `serializationKey` then share one entry in the dehydrated state, and the client shows the result of one service for
// the other. No doc says that a `serializationKey` has to be unique over all services.
import * as Effect from "effect/Effect"
import * as Layer from "effect/Layer"
import * as AsyncResult from "effect/reactivity/AsyncResult"
import * as AtomRegistry from "effect/reactivity/AtomRegistry"
import * as AtomRpc from "effect/reactivity/AtomRpc"
import * as Hydration from "effect/reactivity/Hydration"
import * as Rpc from "effect/rpc/Rpc"
import * as RpcGroup from "effect/rpc/RpcGroup"
import * as RpcTest from "effect/rpc/RpcTest"
import * as Schema from "effect/Schema"

const group = RpcGroup.make(Rpc.make("count", { success: Schema.String }))

class Users extends AtomRpc.Service<Users>()("Users", {
  group,
  protocol: group.toLayer({ count: () => Effect.succeed("users") }),
  makeEffect: RpcTest.makeClient(group, { flatten: true })
}) {}
class Orders extends AtomRpc.Service<Orders>()("Orders", {
  group,
  protocol: Layer.fresh(group.toLayer({ count: () => Effect.succeed("orders") })),
  makeEffect: RpcTest.makeClient(group, { flatten: true })
}) {}

const users = Users.query("count", undefined, { serializationKey: "all" })
const orders = Orders.query("count", undefined, { serializationKey: "all" })

const server = AtomRegistry.make()
server.mount(users)
server.mount(orders)
await new Promise((resolve) => setTimeout(resolve, 50))
const state = Hydration.dehydrate(server)
server.dispose()

const client = AtomRegistry.make()
Hydration.hydrate(client, state)
const seen = [client.get(users), client.get(orders)].map((result) => AsyncResult.getOrElse(result, () => "nothing"))
client.dispose()
console.log(`${state.length} entries; users show "${seen[0]}" and orders show "${seen[1]}"`)
process.exitCode = seen[0] === "users" && seen[1] === "orders" ? 0 : 1
