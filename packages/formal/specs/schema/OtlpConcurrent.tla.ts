// @heap 10000
// @mutant observability/OtlpExporter.ts :: inFlight.size < concurrency && !isStopped() => !isStopped()
import * as otlp from "./otlp.ts"

// One item per request, two requests at a time: they finish in any order.
otlp.start({ batch: 1, concurrency: 2 })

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

export const respond = (index: 0 | 1, status: 200 | 400) => otlp.respond(index, status)

/** @fair */
export const startShutdown = () => otlp.startShutdown()

/** @fair */
export const runTask = (index: 0 | 1 | 2) => otlp.runTask(index)

/** @fair */
export const runTimer = () => otlp.runTimer()

export const staysInItsLimits = () =>
  otlp.inFlight().length <= 2 && otlp.inFlight().every((size) => size >= 1 && size <= 1)

export const losesNothingElse = () => otlp.losesNothingElse()

export const flushesReturn = () => otlp.flushesReturn()

/** @eventually */
export const settlesEverything = () => otlp.isSettled()

/** @refines ./OtlpExporter.tla */
export const refinesOtlpExporter = () => otlp.abstraction()
