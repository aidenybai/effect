// `tla string-constant.tla.ts` prints `to argument "}", which is not in the domain of the function` and should print "No error has been found".
// `tla StringConstant.tla` and Java TLC accept the cfg. With numbers in place of the strings, this check passes too.
let rows: ReadonlyArray<string> = []

export const add = (row: "a" | "b") => {
  if (rows.length < 2) rows = [...rows, row]
}

/** @refines ./StringConstant.tla */
export const refines = () => ({ rows: new Set(rows) })
