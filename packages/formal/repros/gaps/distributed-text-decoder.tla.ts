// `tla distributed-text-decoder.tla.ts` prints "tla-ts can't run the host's TextDecoder". `TextEncoder` works, and
// Effect decodes the tokens of a DurableDeferred with it, so it should find that `isSame` holds.
let text = "a"

export const roundTrip = () => {
  text = new TextDecoder().decode(new TextEncoder().encode(text))
}

export const isSame = () => text === "a"
