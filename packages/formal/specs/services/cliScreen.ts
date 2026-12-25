/** What a terminal of `width` columns shows, for the control sequences that prompts use. It has no last line. */
export const draw = (output: string, width: number) => {
  const rows: Array<Array<string>> = [[]]
  let row = 0
  let column = 0
  let saved: readonly [number, number] = [0, 0]
  // After the last column the cursor waits, and only the next character goes to a new line.
  let isWaiting = false
  let index = 0
  while (index < output.length) {
    const char = output[index++]
    if (char === "\x1b") {
      const start = ++index
      while (!/[A-Za-z]/.test(output[index])) index++
      const count = Math.max(1, Number(output.slice(start, index)) || 1)
      const command = output[index++]
      if (command === "A") row = Math.max(0, row - count)
      else if (command === "B") row += count
      else if (command === "G") column = count - 1
      else if (command === "K") rows[row] = []
      else if (command === "s") saved = [row, column]
      else if (command === "u") [row, column] = saved
      else if (!"mhl".includes(command)) throw new Error(`unknown sequence ${command}`)
      if (!"Kmhls".includes(command)) isWaiting = false
    } else if (char === "\n") {
      row++
      column = 0
      isWaiting = false
    } else if (char !== "\x07") {
      if (isWaiting) {
        row++
        column = 0
      }
      while (rows.length <= row) rows.push([])
      while (rows[row].length < column) rows[row].push(" ")
      rows[row][column] = char
      isWaiting = column === width - 1
      if (!isWaiting) column++
    }
    while (rows.length <= row) rows.push([])
  }
  return rows.map((line) => line.join("").trimEnd()).join("\n").trimEnd()
}
