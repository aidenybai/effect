-------------------------- MODULE JwksRemoteProofs ---------------------------
EXTENDS JwksRemote, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE Times DEF Inv, TypeOK, Answers
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW c \in Callers, NEW kid \in Kids, Ask(c, kid) PROVE Inv'
    BY <2>1 DEF Ask
  <2>2. ASSUME NEW c \in Callers, NEW kid \in Kids, Fetch(c, kid) PROVE Inv'
    BY <2>2 DEF Fetch
  <2>3. ASSUME NEW set \in SUBSET Kids, Succeed(set) PROVE Inv'
    BY <2>3 DEF Succeed
  <2>4. CASE Fail
    BY <2>4 DEF Fail
  <2>5. CASE Close
    BY <2>5 DEF Close
  <2>6. CASE Tick
    BY <2>6 DEF Tick
  <2>8. ASSUME NEW c \in Callers, Interrupt(c) PROVE Inv'
    BY <2>8 DEF Interrupt
  <2>7. CASE UNCHANGED vars
    BY <2>7 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF Next, End
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Freshness == Spec => Current
<1> DEFINE Step == \A c \in Callers: answer'[c] = "found" /\ (answer[c] # "found" \/ wanted'[c] # wanted[c]) =>
      wanted'[c] \in keys' /\ now' < until' /\ until' <= now' + TimeToLive
<1>1. Inv /\ [Next]_vars => [Step]_vars
  <2> SUFFICES ASSUME Inv, Next PROVE Step
    OBVIOUS
  <2> USE Times DEF Inv, TypeOK, Answers, IsFresh
  <2>1. ASSUME NEW c \in Callers, NEW kid \in Kids, Ask(c, kid) PROVE Step
    BY <2>1 DEF Ask
  <2>2. ASSUME NEW c \in Callers, NEW kid \in Kids, Fetch(c, kid) PROVE Step
    BY <2>2 DEF Fetch
  <2>3. ASSUME NEW set \in SUBSET Kids, Succeed(set) PROVE Step
    BY <2>3 DEF Succeed
  <2>4. CASE Fail
    BY <2>4 DEF Fail
  <2>5. CASE Close
    BY <2>5 DEF Close
  <2>6. CASE Tick
    BY <2>6 DEF Tick
  <2>7. ASSUME NEW c \in Callers, Interrupt(c) PROVE Step
    BY <2>7 DEF Interrupt
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7 DEF Next, End
<1> QED BY <1>1, Safety, PTL DEF Spec, Current

THEOREM Requests == Spec => Spaced /\ Shared
<1>1. Inv /\ [Next]_vars =>
        /\ [~isFetching /\ isFetching' => now - lastAttempt >= Cooldown \/ (~hasFailed /\ now >= until)]_vars
        /\ [isFetching /\ isFetching' => lastAttempt' = lastAttempt]_vars
  BY Times DEF Inv, TypeOK, Next, End, Ask, Fetch, Succeed, Fail, Close, Interrupt, Tick, IsFresh, IsCooling, vars
<1> QED BY <1>1, Safety, PTL DEF Spec, Spaced, Shared

LEMMA Answered == ASSUME NEW c PROVE FairSpec => (Waits(c) ~> ~Waits(c))
<1>1. Inv /\ Waits(c) /\ <<End>>_vars => ~Waits(c)'
  BY DEF Inv, TypeOK, Answers, End, Fail, Succeed, Waits
<1>2. Inv /\ Waits(c) => ENABLED <<End>>_vars
  <2> SUFFICES ASSUME Inv, Waits(c) PROVE ENABLED <<End>>_vars
    OBVIOUS
  <2>1. isFetching = TRUE
    BY DEF Inv, TypeOK, Waits
  <2> QED BY <2>1, ExpandENABLED DEF End, Fail, Succeed, vars
<1>3. FairSpec => []Inv
  BY Safety DEF FairSpec
<1> QED BY <1>1, <1>2, <1>3, PTL DEF FairSpec

THEOREM Liveness == FairSpec => Ends
BY Answered DEF Ends
=============================================================================
