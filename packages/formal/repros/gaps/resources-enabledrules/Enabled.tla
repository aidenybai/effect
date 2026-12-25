------------------------------ MODULE Enabled ------------------------------
(* `tla tlapm Enabled.tla` prints "Unknown prover: enabledrules" and fails the first theorem below.  *)
(* It should prove all obligations, as tlapm 1.6.0-pre does: the TLAPS module defines ENABLEDrules.  *)
EXTENDS TLAPS, Integers

VARIABLE x

Up == x' = x + 1
Down == x' = x - 1

THEOREM (ENABLED Up) => ENABLED (Up \/ Down)
<1>1. Up => Up \/ Down
  OBVIOUS
<1> QED
  BY <1>1, ENABLEDrules
=============================================================================
