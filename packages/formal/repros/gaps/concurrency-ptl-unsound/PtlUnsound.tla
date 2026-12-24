`tla tlapm --nofp PtlUnsound.tla` prints "All 4 obligations proved", and should fail as `tlapm` does.

The theorem is false: when x goes from 0 to 1, f = 0 is in {x} at first, but f = x
doesn't always hold. PTL may use a step at every moment only if the step's assumptions
hold at every moment. tla-ts treats the bound of `NEW f \in S` as such an assumption,
also when S mentions a variable. It does reject `ASSUME f = x PROVE [](f = x)`.

----------------------------- MODULE PtlUnsound -----------------------------
EXTENDS TLAPS

VARIABLE x

THEOREM False == ASSUME NEW f \in {x} PROVE [](f = x)
<1>1. f = x
  OBVIOUS
<1> QED BY <1>1, PTL
=============================================================================
