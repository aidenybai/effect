\* `tla tlapm NewConstant.tla` proves everything. tlapm fails the last PTL step because of `NEW v \in {0}`, and
\* proves it with `NEW v, v \in {0}`. The theorem is true, so only the verdicts differ, not the soundness.
---- MODULE NewConstant ----
EXTENDS Naturals, TLAPS
VARIABLE x
At(v) == x = v
Leave == x = 0 /\ x' = 1

THEOREM ASSUME NEW v \in {0} PROVE [][Leave]_x /\ WF_x(Leave) => (At(v) ~> At(1))
<1>1. At(v) /\ [Leave]_x => At(v)' \/ At(1)'
  BY DEF At, Leave
<1>2. At(v) /\ <<Leave>>_x => At(1)'
  BY DEF At, Leave
<1>3. At(v) => ENABLED <<Leave>>_x
  BY ExpandENABLED DEF At, Leave
<1> QED BY <1>1, <1>2, <1>3, PTL
====
