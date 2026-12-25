------------------------ MODULE WebSocketSessionProofs ------------------------
EXTENDS WebSocketSession, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE Constants DEF Inv, TypeOK, Bounded, PausedWhenFull, PullsWhenEmpty, WritesAtOnce, NothingHeld, reading, writing
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Start
    BY <2>1 DEF Start
  <2>2. CASE Connect
    BY <2>2 DEF Connect
  <2>3. CASE Message
    BY <2>3 DEF Message
  <2>4. CASE Pull
    BY <2>4 DEF Pull
  <2>5. CASE CancelPull
    BY <2>5 DEF CancelPull
  <2>6. CASE End
    BY <2>6 DEF End
  <2>7. CASE Release
    BY <2>7 DEF Release
  <2>8. CASE Write
    BY <2>8 DEF Write
  <2>9. CASE UNCHANGED vars
    BY <2>9 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Liveness == FairSpec => PullEnds
<1>1. isPulling /\ [Next]_vars => isPulling' \/ (~isPulling)'
  OBVIOUS
<1>2. isPulling /\ <<Next /\ End>>_vars => (~isPulling)'
  BY DEF End
<1>3. Inv /\ isPulling => ENABLED <<End>>_vars
  BY ExpandENABLED DEF Inv, PullsWhenEmpty, WritesAtOnce, End, vars, reading, writing
<1>4. FairSpec => []Inv
  BY Safety DEF FairSpec
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF FairSpec, Spec, PullEnds
=============================================================================
