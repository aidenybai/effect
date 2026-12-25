------------------------- MODULE WorkerSessionProofs --------------------------
EXTENDS WorkerSession, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE DEF Inv, TypeOK, Accounted, NothingWaits, Phases
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Run
    BY <2>1 DEF Run
  <2>2. CASE Connect
    BY <2>2 DEF Connect
  <2>3. CASE Send
    BY <2>3 DEF Send, Post, Keep
  <2>4. CASE Stop
    BY <2>4 DEF Stop
  <2>5. CASE End
    BY <2>5 DEF End, Discard
  <2>7. CASE Halt
    BY <2>7 DEF Halt, Discard
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

(* Without a run that ended, nothing is lost. *)
THEOREM Delivered == Spec => [](phase = "ready" /\ dropped = 0 => posted = sent)
<1>1. Inv => (phase = "ready" /\ dropped = 0 => posted = sent)
  BY DEF Inv, TypeOK, Accounted, NothingWaits
<1> QED BY <1>1, Safety, PTL

THEOREM Progress == FairSpec => Emptied
<1> DEFINE Starting == phase = "starting"
           Stopping == phase = "stopping"
           Empty == buffered = 0
<1>1. Starting /\ [Next]_vars => Starting' \/ Stopping' \/ Empty'
  BY DEF Next, vars, Run, Connect, Send, Stop, End, Halt, Discard
<1>2. Starting /\ <<Next /\ Connect>>_vars => Empty'
  BY DEF Connect
<1>3. Starting => ENABLED <<Connect>>_vars
  BY ExpandENABLED DEF Connect, vars
<1>4. Stopping /\ [Next]_vars => Stopping' \/ Empty'
  BY DEF Next, vars, Run, Connect, Send, Stop, End, Halt, Discard
<1>5. Stopping /\ <<Next /\ End>>_vars => Empty'
  BY DEF End, Discard
<1>6. Stopping => ENABLED <<End>>_vars
  BY ExpandENABLED DEF End, Discard, vars
<1>7. FairSpec => (Stopping ~> Empty)
  BY <1>4, <1>5, <1>6, PTL DEF FairSpec, Spec
<1>8. FairSpec => (Starting ~> (Stopping \/ Empty))
  BY <1>1, <1>2, <1>3, PTL DEF FairSpec, Spec
<1> QED BY <1>7, <1>8, PTL DEF Emptied
=============================================================================
