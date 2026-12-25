// `String.capitalize` works on the first code point, so it gives an upper case letter also when that takes two code
// units. `pascalCase` and `snakeToPascal` work on the first code unit and leave such a letter in lower case, although
// the letters after it are changed. The docs of `pascalCase` don't say what a letter is.
import * as String from "effect/String"

const small = "\u{10428}" // DESERET SMALL LETTER LONG I
const big = small.toUpperCase()
const actual = {
  capitalize: String.capitalize(small + "a") === big + "a",
  pascalCase: String.pascalCase(small + "a") === big + "a",
  snakeToPascal: String.snakeToPascal(small + "a") === big + "a",
  snakeToCamel: String.snakeToCamel(`a_${small}`) === `a${big}`
}
console.log("the first letter is upper case:", actual)
process.exitCode = Object.values(actual).every((isUpper) => isUpper) ? 0 : 1
