------------------------- MODULE GraphqlSocketProofs -------------------------
EXTENDS GraphqlSocket, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE DEF Inv, TypeOK, Links, States, Active
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW o \in Operations, Start(o) PROVE Inv'
    <3>1. CASE link = "ready"
      BY <2>1, <3>1 DEF Start
    <3>2. CASE link # "ready"
      BY <2>1, <3>2 DEF Start
    <3> QED BY <3>1, <3>2
  <2>2. ASSUME NEW o \in Operations, End(o) PROVE Inv'
    <3>1. CASE IsLast(o)
      BY <2>2, <3>1 DEF End, IsLast
    <3>2. CASE ~IsLast(o)
      BY <2>2, <3>2 DEF End, IsLast
    <3> QED BY <3>1, <3>2
  <2>3. CASE Acknowledge
    BY <2>3 DEF Acknowledge
  <2>4. CASE Lose
    BY <2>4 DEF Lose
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next, Answer
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Over == Spec => Final
<1>1. Inv /\ [Next]_vars => [\A o \in Operations: state[o] \in {"ended", "failed"} => state'[o] = state[o]]_vars
  BY DEF Inv, TypeOK, Next, Answer, Start, End, Acknowledge, Lose, Active
<1> QED BY <1>1, Safety, PTL DEF Spec, Final

LEMMA Settled == ASSUME NEW o PROVE FairSpec => (Waits(o) ~> ~Waits(o))
<1>1. Inv /\ Waits(o) /\ <<link = "opening" /\ Answer>>_vars => ~Waits(o)'
  BY DEF Inv, TypeOK, Answer, Acknowledge, Lose, Waits, Active
<1>2. Inv /\ Waits(o) => ENABLED <<link = "opening" /\ Answer>>_vars
  <2> SUFFICES ASSUME Inv, Waits(o) PROVE ENABLED <<link = "opening" /\ Answer>>_vars
    OBVIOUS
  <2>1. link = "opening"
    BY DEF Inv, Waits
  <2> QED BY <2>1, ExpandENABLED DEF Answer, Acknowledge, Lose, vars
<1>3. FairSpec => []Inv
  BY Safety DEF FairSpec
<1> QED BY <1>1, <1>2, <1>3, PTL DEF FairSpec

THEOREM Liveness == FairSpec => Settles
BY Settled DEF Settles
=============================================================================
