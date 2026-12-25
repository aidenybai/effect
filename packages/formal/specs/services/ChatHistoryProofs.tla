-------------------------- MODULE ChatHistoryProofs ---------------------------
EXTENDS ChatHistory, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE DEF Inv, TypeOK, TakesTurns, UpToDate, Follows, Apart
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW c \in Calls, Ask(c) PROVE Inv'
    BY <2>1 DEF Ask
  <2>2. ASSUME NEW c \in Calls, GiveUp(c) PROVE Inv'
    BY <2>2 DEF GiveUp
  <2>3. ASSUME NEW c \in Calls, Keep(c) PROVE Inv'
    <3>1. TypeOK' /\ TakesTurns' /\ UpToDate'
      BY <2>3 DEF Keep
    <3>2. Follows'
      BY <2>3 DEF Keep
    <3>3. Apart'
      BY <2>3 DEF Keep
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. ASSUME NEW c \in Calls, Drop(c) PROVE Inv'
    BY <2>4 DEF Drop
  <2>6. ASSUME NEW c \in Calls, Skip(c) PROVE Inv'
    <3>1. TypeOK' /\ TakesTurns' /\ UpToDate'
      BY <2>6 DEF Skip
    <3>2. Follows'
      BY <2>6 DEF Skip
    <3>3. Apart'
      BY <2>6 DEF Skip
    <3> QED BY <3>1, <3>2, <3>3
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM History == Spec => Grows
<1>1. Inv /\ [Next]_vars
        => [size' >= size /\ \A c \in Calls : place[c] # 0 => place'[c] = place[c]]_vars
  BY DEF Inv, TypeOK, Follows, Next, vars, Ask, GiveUp, Keep, Drop, Skip
<1> QED BY <1>1, Safety, PTL DEF Spec, Grows

THEOREM Liveness == FairSpec => Ends
<1> SUFFICES ASSUME NEW c, c \in Calls PROVE FairSpec => (phase[c] = "asking" ~> phase[c] # "asking")
  BY DEF Ends
<1> DEFINE Asking == phase[c] = "asking"
           Rested == phase[c] # "asking"
<1>1. Asking /\ [Next]_vars => Asking' \/ Rested'
  OBVIOUS
<1>2. Inv /\ Asking /\ <<Next /\ Keep(c)>>_vars => Rested'
  BY DEF Inv, TypeOK, Keep
<1>3. Inv /\ Asking => ENABLED <<Keep(c)>>_vars
  BY ExpandENABLED DEF Inv, TypeOK, Keep, vars
<1>4. FairSpec => []Inv
  BY Safety DEF FairSpec
<1>5. FairSpec => WF_vars(Keep(c))
  BY DEF FairSpec
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF FairSpec, Spec
=============================================================================
