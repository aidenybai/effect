\* `tla tlapm --nofp stm_new_in_set_ptl.tla` prints "All 4 obligations proved". It should fail 1 of 4 as OCaml
\* tlapm does: under `NEW f \in S`, tlapm doesn't box a step before it gives it to PTL. With `NEW f, f \in S` it does.
------------------------ MODULE stm_new_in_set_ptl ------------------------
EXTENDS TLAPS

CONSTANT S
VARIABLE x

P(f) == x = f

THEOREM ASSUME NEW f \in S PROVE [](P(f) => x = f)
<1>1. P(f) => x = f
  BY DEF P
<1> QED BY <1>1, PTL
=============================================================================
