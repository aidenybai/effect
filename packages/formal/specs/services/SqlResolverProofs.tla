------------------------- MODULE SqlResolverProofs ---------------------------
EXTENDS SqlResolver, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE DEF Inv, TypeOK, Phases, Answers, OneTransaction, Disjoint, Sent, Pending, RightAnswer
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW r \in Request, Ask(r) PROVE Inv'
    BY <2>1 DEF Ask
  <2>2. ASSUME NEW r \in Request, Interrupt(r) PROVE Inv'
    BY <2>2 DEF Interrupt
  <2>3. ASSUME NEW t \in Transaction, Send(t) PROVE Inv'
    <3> DEFINE batch == Waiting(t)
    <3>1. /\ batches' = batches \cup {batch} /\ answer' = answer
          /\ phase' = [r \in Request |-> IF r \in batch THEN "running" ELSE phase[r]]
      BY <2>3 DEF Send
    <3>2. batch \in SUBSET Request /\ \A r \in batch: phase[r] = "waiting" /\ Home[r] = t
      BY DEF Waiting
    <3> HIDE DEF batch
    <3>3. TypeOK'
      BY <3>1, <3>2
    <3>4. OneTransaction'
      BY <3>1, <3>2
    <3>5. \A b \in batches: \A r \in Request: ~(r \in b /\ r \in batch)
      BY <3>2
    <3>6. Disjoint'
      BY <3>1, <3>5
    <3>7. Sent' /\ Pending' /\ RightAnswer'
      BY <3>1, <3>2, <3>5
    <3> QED BY <3>3, <3>4, <3>6, <3>7
  <2>4. ASSUME NEW r \in Request, Receive(r) PROVE Inv'
    <3> PICK batch \in batches:
          /\ r \in batch
          /\ batches' = batches \ {batch}
          /\ phase' = [q \in Request |-> IF q \in batch /\ phase[q] = "running" THEN "answered" ELSE phase[q]]
          /\ answer' = [q \in Request |->
               IF q \in batch /\ phase[q] = "running" THEN IF IdOf[q] \in Rows THEN "row" ELSE "missing" ELSE answer[q]]
      BY <2>4 DEF Receive
    <3>1. \A b \in batches': b \in batches /\ \A q \in b: q \notin batch
      OBVIOUS
    <3>2. TypeOK'
      OBVIOUS
    <3>3. OneTransaction' /\ Disjoint' /\ Sent'
      BY <3>1, <3>2
    <3>4. Pending'
      OBVIOUS
    <3>5. RightAnswer'
      OBVIOUS
    <3> QED BY <3>2, <3>3, <3>4, <3>5
  <2>5. ASSUME Drop PROVE Inv'
    BY <2>5 DEF Drop
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

(* Every request that waits ends. *)
THEOREM Liveness == FairSpec => Ends
<1> DEFINE W(r) == phase[r] = "waiting"
           R(r) == phase[r] = "running"
           D(r) == phase[r] \in {"answered", "interrupted"}
<1>1. ASSUME NEW r, r \in Request PROVE FairSpec => (W(r) ~> D(r))
  <2>1. Inv /\ W(r) /\ [Next]_vars => W(r)' \/ R(r)' \/ D(r)'
    BY <1>1 DEF Inv, TypeOK, Next, Ask, Send, Receive, Interrupt, Drop, vars
  <2>2. Inv /\ W(r) /\ <<Next /\ Send(Home[r])>>_vars => R(r)' \/ D(r)'
    BY <1>1 DEF Send, Waiting
  <2>3. Inv /\ W(r) => ENABLED <<Send(Home[r])>>_vars
    <3> SUFFICES ASSUME Inv, W(r) PROVE ENABLED <<Send(Home[r])>>_vars
      OBVIOUS
    <3>1. r \in Waiting(Home[r])
      BY <1>1 DEF Waiting
    <3>2. [q \in Request |-> IF q \in Waiting(Home[r]) THEN "running" ELSE phase[q]] # phase
      BY <1>1, <3>1
    <3> QED BY <3>1, <3>2, ExpandENABLED DEF Send, vars
  <2>4. Inv /\ R(r) /\ [Next]_vars => R(r)' \/ D(r)'
    BY <1>1 DEF Inv, TypeOK, Next, Ask, Send, Waiting, Receive, Interrupt, Drop, vars
  <2>5. Inv /\ R(r) /\ <<Next /\ Receive(r)>>_vars => D(r)'
    BY <1>1 DEF Receive
  <2>6. Inv /\ R(r) => ENABLED <<Receive(r)>>_vars
    <3> SUFFICES ASSUME Inv, R(r) PROVE ENABLED <<Receive(r)>>_vars
      OBVIOUS
    <3>1. PICK batch \in batches: r \in batch
      BY <1>1 DEF Inv, Pending
    <3>2. batches \ {batch} # batches
      BY <3>1
    <3> QED BY <3>1, <3>2, ExpandENABLED DEF Receive, vars
  <2>7. FairSpec => []Inv /\ [][Next]_vars /\ WF_vars(Send(Home[r])) /\ WF_vars(Receive(r))
    BY <1>1, Safety DEF FairSpec, Spec
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, PTL
<1> QED BY <1>1 DEF Ends
=============================================================================
