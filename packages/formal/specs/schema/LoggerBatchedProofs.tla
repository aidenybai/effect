------------------------- MODULE LoggerBatchedProofs -------------------------
EXTENDS LoggerBatched, TLAPS

LEMMA Preserved == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE DEF Inv, TypeOK, InOrder, NothingLeft
<1>1. CASE Log
  BY <1>1 DEF Log
<1>2. CASE Window
  BY <1>2 DEF Window
<1>3. CASE Flushed
  BY <1>3 DEF Flushed
<1>4. CASE Close
  BY <1>4 DEF Close
<1>5. CASE Drain
  BY <1>5 DEF Drain
<1>6. CASE Closed
  BY <1>6 DEF Closed
<1>7. CASE UNCHANGED vars
  BY <1>7 DEF vars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, InOrder, NothingLeft
<1> QED BY <1>1, Preserved, PTL DEF Spec

(* The stages of a close: a flush runs, the last one starts, it runs, and the scope is closed. *)
Waits == Inv /\ closing /\ ~drained /\ flushed < taken
Ready == Inv /\ closing /\ ~drained /\ flushed = taken
Drains == Inv /\ drained /\ flushed < taken
Ends == Inv /\ drained /\ flushed = taken

LEMMA AfterWaits == Spec /\ WF_vars(Flushed) => (Waits ~> (Ready \/ closed))
<1> USE DEF Inv, TypeOK, InOrder, NothingLeft
<1>1. Waits /\ [Next]_vars => Waits' \/ (Ready \/ closed)'
  <2> SUFFICES ASSUME Waits, [Next]_vars, Inv' PROVE Waits' \/ (Ready \/ closed)'
    BY Preserved DEF Waits
  <2> QED BY DEF Waits, Ready, Next, vars, Log, Window, Flushed, Close, Drain, Closed
<1>2. Waits /\ <<Flushed>>_vars => (Ready \/ closed)'
  BY DEF Waits, Ready, Flushed
<1>3. Waits => ENABLED <<Flushed>>_vars
  BY ExpandENABLED DEF Waits, Flushed, vars
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec

LEMMA AfterReady == Spec /\ WF_vars(Drain) => (Ready ~> (Drains \/ Ends))
<1> USE DEF Inv, TypeOK, InOrder, NothingLeft
<1>1. Ready /\ [Next]_vars => Ready' \/ (Drains \/ Ends)'
  <2> SUFFICES ASSUME Ready, [Next]_vars, Inv' PROVE Ready' \/ (Drains \/ Ends)'
    BY Preserved DEF Ready
  <2> QED BY DEF Ready, Drains, Ends, Next, vars, Log, Window, Flushed, Close, Drain, Closed
<1>2. Ready /\ <<Drain>>_vars => (Drains \/ Ends)'
  BY DEF Ready, Drains, Ends, Drain
<1>3. Ready => ENABLED <<Drain>>_vars
  BY ExpandENABLED DEF Ready, Drain, vars
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec

LEMMA AfterDrains == Spec /\ WF_vars(Flushed) => (Drains ~> Ends)
<1> USE DEF Inv, TypeOK, InOrder, NothingLeft
<1>1. Drains /\ [Next]_vars => Drains' \/ Ends'
  <2> SUFFICES ASSUME Drains, [Next]_vars, Inv' PROVE Drains' \/ Ends'
    BY Preserved DEF Drains
  <2> QED BY DEF Drains, Ends, Next, vars, Log, Window, Flushed, Close, Drain, Closed
<1>2. Drains /\ <<Flushed>>_vars => Ends'
  BY DEF Drains, Ends, Flushed
<1>3. Drains => ENABLED <<Flushed>>_vars
  BY ExpandENABLED DEF Drains, Flushed, vars
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec

LEMMA AfterEnds == Spec /\ WF_vars(Closed) => (Ends ~> closed)
<1> USE DEF Inv, TypeOK, InOrder, NothingLeft
<1>1. Ends /\ [Next]_vars => Ends' \/ closed'
  <2> SUFFICES ASSUME Ends, [Next]_vars, Inv' PROVE Ends' \/ closed'
    BY Preserved DEF Ends
  <2> QED BY DEF Ends, Next, vars, Log, Window, Flushed, Close, Drain, Closed
<1>2. Ends /\ <<Closed>>_vars => closed'
  BY DEF Ends, Closed
<1>3. Ends => closed \/ ENABLED <<Closed>>_vars
  BY ExpandENABLED DEF Ends, Closed, vars
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec

THEOREM Liveness == FairSpec => ScopeCloses
<1>1. Inv /\ closing => Waits \/ Ready \/ Drains \/ Ends
  BY DEF Inv, TypeOK, InOrder, Waits, Ready, Drains, Ends
<1> QED BY <1>1, Safety, AfterWaits, AfterReady, AfterDrains, AfterEnds, PTL DEF FairSpec, ScopeCloses
=============================================================================
