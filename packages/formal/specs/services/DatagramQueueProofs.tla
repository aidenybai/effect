------------------------- MODULE DatagramQueueProofs --------------------------
EXTENDS DatagramQueue, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE Constants DEF Inv, TypeOK, Accounted, Ordered, KeepsNewest, KeepsOldest, NobodyWaits
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Packet /\ Wake
    BY <2>1 DEF Packet, Wake
  <2>2. CASE Packet /\ Store
    BY <2>2 DEF Packet, Store
  <2>3. CASE Packet /\ Overflow
    BY <2>3 DEF Packet, Overflow
  <2>4. CASE Take
    BY <2>4 DEF Take
  <2>5. CASE Wait
    BY <2>5 DEF Wait
  <2>6. CASE Cancel
    BY <2>6 DEF Cancel
  <2>7. CASE Fail
    BY <2>7 DEF Fail
  <2>9. CASE Close
    BY <2>9 DEF Close
  <2>8. CASE UNCHANGED vars
    BY <2>8 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9 DEF Next, Packet
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM InOrder == Spec => Increasing
<1>1. Inv /\ [Next]_vars => [last' >= last]_vars
  BY DEF Inv, TypeOK, Ordered, KeepsOldest, NobodyWaits, Next, vars, Packet, Wake, Store, Overflow, Take, Wait,
    Cancel, Fail, Close
<1> QED BY <1>1, Safety, PTL DEF Spec, Increasing

THEOREM Liveness == FairSpec => Served
<1> SUFFICES ASSUME NEW n, n \in Nat PROVE FairSpec => ((waiting = n /\ n > 0) ~> waiting # n)
  BY DEF Served
<1> DEFINE Waits == waiting = n /\ n > 0
           Changed == waiting # n
<1>1. Waits /\ [Next]_vars => Waits' \/ Changed'
  OBVIOUS
<1>2. Inv /\ Waits /\ <<Next /\ Packet>>_vars => Changed'
  BY DEF Inv, TypeOK, Packet, Wake, Store, Overflow
<1>3. Inv /\ Waits => ENABLED <<Packet>>_vars
  BY ExpandENABLED DEF Inv, TypeOK, NobodyWaits, Packet, Wake, Store, Overflow, vars
<1>4. FairSpec => []Inv
  BY Safety DEF FairSpec
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF FairSpec, Spec
=============================================================================
