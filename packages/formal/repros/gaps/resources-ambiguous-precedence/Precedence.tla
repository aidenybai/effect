\* `tla tlapm Precedence.tla` proves the theorem. It should print a parse error, as the model checker `tla` and the OCaml tlapm do: \/ and /\ need parentheses here.
----------------------------- MODULE Precedence -----------------------------
EXTENDS TLAPS

THEOREM ASSUME NEW a \in BOOLEAN, NEW b \in BOOLEAN, NEW c \in BOOLEAN
        PROVE  a \/ b /\ c => a \/ b
  OBVIOUS
=============================================================================
