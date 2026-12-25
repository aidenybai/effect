// tla data-large-literals.tla.ts rejects the parameter, as its literals have to be integers of 32 bits, strings or
// booleans. It should call `isDouble` with the three numbers, as it takes them everywhere else.
export const isDouble = (n: 0.5 | 9007199254740991 | -1e21) => {
  if (n * 2 !== n + n) throw new Error("not a double")
}
