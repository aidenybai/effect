--------------------------- MODULE RpcStreamProofs ----------------------------
EXTENDS RpcStream, TLAPS

LEMMA Step == Inv /\ [Next]_vars => Inv'
<1> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
  OBVIOUS
<1> USE Sizes DEF Inv, TypeOK
<1>1. CASE Send
  <2>1. TypeOK'
    BY <1>1 DEF Send, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>1 DEF Send, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>1 DEF Send, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>1 DEF Send, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>2. CASE Finish
  <2>1. TypeOK'
    BY <1>2 DEF Finish, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>2 DEF Finish, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>2 DEF Finish, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>2 DEF Finish, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>3. CASE ReceiveAck
  <2>1. TypeOK'
    BY <1>3 DEF ReceiveAck, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>3 DEF ReceiveAck, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>3 DEF ReceiveAck, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>3 DEF ReceiveAck, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>4. CASE ReceiveInterrupt
  <2>1. TypeOK'
    BY <1>4 DEF ReceiveInterrupt, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>4 DEF ReceiveInterrupt, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>4 DEF ReceiveInterrupt, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>4 DEF ReceiveInterrupt, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>5. CASE ReceiveChunk
  <2>1. TypeOK'
    BY <1>5 DEF ReceiveChunk, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>5 DEF ReceiveChunk, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>5 DEF ReceiveChunk, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>5 DEF ReceiveChunk, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>6. CASE ReceiveExit
  <2>1. TypeOK'
    BY <1>6 DEF ReceiveExit, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>6 DEF ReceiveExit, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>6 DEF ReceiveExit, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>6 DEF ReceiveExit, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>7. CASE Take
  <2>1. TypeOK'
    <3>1. buffered \in 1..Capacity /\ buffered - 1 \in 0..Capacity /\ taken + 1 \in Nat
      BY <1>7 DEF Take
    <3> QED BY <1>7, <3>1 DEF Take
  <2>2. Accounted'
    BY <1>7 DEF Take, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>7 DEF Take, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>7 DEF Take, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>8. CASE Cancel
  <2>1. TypeOK'
    BY <1>8 DEF Cancel, Accounted, OneAtATime, Ended, Bit
  <2>2. Accounted'
    BY <1>8 DEF Cancel, Accounted, OneAtATime, Ended, Bit
  <2>3. OneAtATime'
    BY <1>8 DEF Cancel, OneAtATime, Ended, Bit
  <2>4. Ended'
    BY <1>8 DEF Cancel, Accounted, OneAtATime, Ended, Bit
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>9. CASE UNCHANGED vars
  BY <1>9 DEF vars, Accounted, OneAtATime, Ended, Bit
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9 DEF Next

THEOREM Safety == Spec => []Inv
<1>1. Init => Inv
  BY Sizes DEF Init, Inv, TypeOK, Accounted, OneAtATime, Ended, Bit
<1> QED BY <1>1, Step, PTL DEF Spec

THEOREM Results == Spec => [](Complete /\ Bounded)
<1>1. Inv => Complete /\ Bounded
  BY Sizes DEF Inv, TypeOK, Accounted, OneAtATime, Ended, Bit, Complete, Bounded
<1> QED BY <1>1, Safety, PTL

THEOREM ServerStops == FairSpec => Stops
<1> DEFINE Gone == client = "cancelled"
           Asked == Gone /\ isInterruptUp /\ isAckUp
           Told == Gone /\ isInterruptUp /\ ~isAckUp
           Stopping == Gone /\ server = "stopping"
           Done == server = "done"
<1>1. Inv /\ Gone => Asked \/ Told \/ Stopping \/ Done
  BY DEF Inv, TypeOK, Ended
<1>2. Inv /\ Asked /\ [Next]_vars => Asked' \/ Told'
  BY DEF Inv, TypeOK, Next, vars, Send, Finish, ReceiveAck, ReceiveInterrupt, ReceiveChunk, ReceiveExit, Take, Cancel
<1>3. Inv /\ Asked /\ <<Next /\ ReceiveAck>>_vars => Told'
  BY DEF ReceiveAck
<1>4. Inv /\ Asked => ENABLED <<ReceiveAck>>_vars
  BY ExpandENABLED DEF Inv, TypeOK, ReceiveAck, vars
<1>5. Inv /\ Told /\ [Next]_vars => Told' \/ Stopping' \/ Done'
  BY DEF Inv, TypeOK, Next, vars, Send, Finish, ReceiveAck, ReceiveInterrupt, ReceiveChunk, ReceiveExit, Take, Cancel
<1>6. Inv /\ Told /\ <<Next /\ ReceiveInterrupt>>_vars => Stopping' \/ Done'
  BY DEF ReceiveInterrupt
<1>7. Inv /\ Told => ENABLED <<ReceiveInterrupt>>_vars
  BY ExpandENABLED DEF Inv, TypeOK, ReceiveInterrupt, vars
<1>8. Inv /\ Stopping /\ [Next]_vars => Stopping' \/ Done'
  BY DEF Inv, TypeOK, Next, vars, Send, Finish, ReceiveAck, ReceiveInterrupt, ReceiveChunk, ReceiveExit, Take, Cancel
<1>9. Inv /\ Stopping /\ <<Next /\ Finish>>_vars => Done'
  BY DEF Finish
<1>10. Inv /\ Stopping => ENABLED <<Finish>>_vars
  BY ExpandENABLED DEF Inv, TypeOK, Finish, vars
<1>11. FairSpec => []Inv /\ [][Next]_vars /\ WF_vars(ReceiveAck) /\ WF_vars(ReceiveInterrupt) /\ WF_vars(Finish)
  BY Safety DEF FairSpec, Fairness, Spec
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, PTL DEF Stops
=============================================================================
