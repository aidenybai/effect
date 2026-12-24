------------------------- MODULE PersistedQueueProofs -------------------------
EXTENDS PersistedQueue, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE MaxAttemptsPos, NobodyIsNoElement DEF Done, OneHolder, NeverLost, CanBeTaken, HeldWasTaken, FreshIsZero
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. ASSUME NEW e \in Elements, Offer(e) PROVE Inv'
    BY <2>1 DEF Offer
  <2>2. ASSUME NEW e \in Elements, OfferAgain(e) PROVE Inv'
    BY <2>2 DEF OfferAgain
  <2>3. ASSUME NEW w \in Workers, NEW e \in Elements, Take(w, e) PROVE Inv'
    BY <2>3 DEF Take
  <2>4. ASSUME NEW w \in Workers, Succeed(w) PROVE Inv'
    BY <2>4 DEF Succeed, Settle
  <2>5. ASSUME NEW w \in Workers, Fail(w) PROVE Inv'
    BY <2>5 DEF Fail, Settle
  <2>6. ASSUME NEW w \in Workers, DeadLetter(w) PROVE Inv'
    BY <2>6 DEF DeadLetter, Settle
  <2>7. ASSUME NEW w \in Workers, Interrupt(w) PROVE Inv'
    BY <2>7 DEF Interrupt, Settle
  <2>8. CASE UNCHANGED vars
    BY <2>8 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OneHolder /\ NeverLost /\ CanBeTaken)
<1>1. Inv => OneHolder /\ NeverLost /\ CanBeTaken
  BY DEF Inv
<1> QED BY <1>1, Inductive, PTL

THEOREM Ends == Spec => OnlyDoneByWorker
<1>1. Inv /\ [Next]_vars =>
        [\A e \in Elements : status[e] \notin Done /\ status'[e] \in Done => status[e] = "processing"]_vars
  BY DEF Inv, TypeOK, Next, vars, Offer, OfferAgain, Take, Succeed, Fail, DeadLetter, Interrupt, Settle, Done, NeverLost
<1> QED BY <1>1, Inductive, PTL DEF Spec, OnlyDoneByWorker
===============================================================================
