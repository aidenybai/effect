// @heap 10000
// @mutant observability/OtlpExporter.ts :: requested = started = Math.max(started, requested) => requested = started
// @mutant observability/OtlpExporter.ts :: inFlight.values().next().value ?? started => started
// @mutant observability/OtlpExporter.ts :: fiber.interruptUnsafe() => fiber.pollUnsafe()
import * as otlp from "./otlp.ts"

// Batches of two, one request at a time: the timer sends the half batch.
otlp.start({ batch: 2, concurrency: 1 })

// @fair needs a variable of this module: see repros/gaps/schema-fair-heap.tla.ts.
let pushes = 0

/** @fair */
export const push = () => {
  if (pushes === 3) return
  pushes++
  otlp.push()
}

export const startFlush = () => otlp.startFlush()

export const interruptFlush = () => otlp.interruptFlush()

export const respond = (index: 0, status: 200 | 400) => otlp.respond(index, status)

/** @fair */
export const startShutdown = () => otlp.startShutdown()

/** @fair */
export const runTask = (index: 0 | 1 | 2) => otlp.runTask(index)

/** @fair */
export const runTimer = () => otlp.runTimer()

export const staysInItsLimits = () =>
  otlp.inFlight().length <= 1 && otlp.inFlight().every((size) => size >= 1 && size <= 2)

export const losesNothingElse = () => otlp.losesNothingElse()

export const flushesReturn = () => otlp.flushesReturn()

/** @eventually */
export const settlesEverything = () => otlp.isSettled()

/** @refines ./OtlpExporter.tla */
export const refinesOtlpExporter = () => otlp.abstraction()
