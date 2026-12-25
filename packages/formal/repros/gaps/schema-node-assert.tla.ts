// `tla schema-node-assert.tla.ts` stops with "tla-ts can't load the module node:assert". It should pass, as it does
// under plain node: `TestSchema` of Effect compares with `node:assert`, so its assertions can't be checked on the real source.
import * as assert from "node:assert"

export const comparesDeeply = () => {
  assert.deepStrictEqual({ a: [1] }, { a: [1] })
  return true
}
