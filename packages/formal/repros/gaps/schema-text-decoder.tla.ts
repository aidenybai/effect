// tla schema-text-decoder.tla.ts prints "tla-ts can't run the host's TextDecoder, which JS.tla leaves
// out". It should print "No error has been found": the bytes decode to "é" under plain node.
// `new TextEncoder().encodeInto(...)` fails the same way.
export const decodesUtf8 = () => new TextDecoder().decode(new Uint8Array([0xc3, 0xa9])) === "é"
