--------------------------- MODULE CallbackProofs ----------------------------
EXTENDS Callback, TLAPS

USE PendingNotValue
USE DEF Inv, TypeOK, CleanupOnlyOnInterrupt, OneOutcome, vars

THEOREM Inductive == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, Register, Resume, Interrupt, EndCleanup
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM First == Spec => FirstResumeWins
<1>1. Inv /\ [Next]_vars => [first # Pending => first' = first]_vars
  BY DEF Next, Register, Resume, Interrupt, EndCleanup
<1> QED BY <1>1, Inductive, PTL DEF Spec, FirstResumeWins

LEMMA Enabled == cleanup = "running" => ENABLED <<EndCleanup>>_vars
  BY ExpandENABLED DEF EndCleanup

THEOREM Liveness == Spec => CleansUp
<1> DEFINE P == phase = "interrupted" /\ cleanup = "running"
<1> DEFINE Q == cleanup = "done"
<1>1. Inv /\ P /\ [Next]_vars => P' \/ Q'
  BY DEF Next, Register, Resume, Interrupt, EndCleanup
<1>2. P /\ <<EndCleanup>>_vars => Q'
  BY DEF EndCleanup
<1>3. P => ENABLED <<EndCleanup>>_vars
  BY Enabled
<1>4. Inv /\ phase = "interrupted" => P \/ Q
  OBVIOUS
<1> HIDE DEF P, Q
<1>5. Spec => (P ~> Q)
  BY <1>1, <1>2, <1>3, Inductive, PTL DEF Spec
<1>6. Spec => (phase = "interrupted" ~> Q)
  BY <1>4, <1>5, Inductive, PTL
<1> QED BY <1>6 DEF CleansUp, Q
=============================================================================
