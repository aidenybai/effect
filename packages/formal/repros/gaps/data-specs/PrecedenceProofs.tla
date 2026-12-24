\* tla tlapm PrecedenceProofs.tla proves both theorems, though they contradict each other as numbers: it reads
\* 1 + 3 % 2 as (1 + 3) % 2. It should reject the file: + and % have no relative precedence, as SANY and
\* the OCaml tlapm say.
------------------------- MODULE PrecedenceProofs -------------------------
EXTENDS Integers, TLAPS
THEOREM Wrong == 1 + 3 % 2 = 0
  OBVIOUS
THEOREM Right == 1 + (3 % 2) = 2
  OBVIOUS
=============================================================================
