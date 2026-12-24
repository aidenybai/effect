\* `tla tlapm repros/gaps/schema_mixed_junctions.tla` prints "All 1 obligation proved".
\* It should reject the module, as SANY and tlapm 1.6 do: /\ and \/ have the same
\* precedence, so `A /\ B \/ C` needs parentheses.
---- MODULE schema_mixed_junctions ----
VARIABLE x
A == TRUE
Mixed == A /\ x = 1 \/ x = 0
Init == x = 0
Next == UNCHANGED x
THEOREM Init => Mixed BY DEF Init, Mixed
====
