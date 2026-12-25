------------------------- MODULE RequestBatchProofs -------------------------
EXTENDS RequestBatch, TLAPS

THEOREM Inductive == Spec => []Inv
<1> USE DEF Inv, TypeOK, OneOpenBatch, OneBatchEach, NeverEmpty, NothingLost, OnlyWanted, OnlyAsked
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. ASSUME NEW b \in Batches, NEW r \in Requests, Ask(r, b) PROVE Inv'
    <3>1. \A other \in Batches : r \notin members[other]
      BY <2>1 DEF Ask
    <3>2. TypeOK' /\ OneOpenBatch' /\ OneBatchEach' /\ NeverEmpty'
      BY <2>1, <3>1 DEF Ask
    <3>3. NothingLost'
      BY <2>1 DEF Ask
    <3>4. OnlyWanted' /\ OnlyAsked'
      BY <2>1, <3>1 DEF Ask
    <3> QED BY <3>2, <3>3, <3>4
  <2>2. ASSUME NEW b \in Batches, Run(b) PROVE Inv'
    BY <2>2 DEF Run
  <2>3. ASSUME NEW b \in Batches, NEW r \in Requests, Complete(r, b) PROVE Inv'
    BY <2>3 DEF Complete
  <2>4. ASSUME NEW b \in Batches, Finish(b) PROVE Inv'
    BY <2>4 DEF Finish
  <2>5. ASSUME NEW b \in Batches, NEW r \in Requests, Leave(r, b) PROVE Inv'
    <3>1. CASE phase[b] = "open" /\ members[b] = {r}
      BY <2>5, <3>1 DEF Leave
    <3>2. CASE phase[b] = "open" /\ members[b] # {r}
      <4>1. members'[b] # {}
        BY <2>5, <3>2 DEF Leave
      <4> QED BY <2>5, <3>2, <4>1 DEF Leave
    <3>3. CASE phase[b] # "open"
      BY <2>5, <3>3 DEF Leave
    <3> QED BY <3>1, <3>2, <3>3
  <2>6. CASE UNCHANGED vars
    BY <2>6 DEF vars
  <2> QED
    BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF Next
<1> QED
  BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => [](OneOpenBatch /\ OneBatchEach /\ NeverEmpty /\ NothingLost /\ OnlyWanted)
<1>1. Inv => OneOpenBatch /\ OneBatchEach /\ NeverEmpty /\ NothingLost /\ OnlyWanted
  BY DEF Inv
<1> QED
  BY <1>1, Inductive, PTL

THEOREM Kept == Spec => FixedOnceRunning /\ AnsweredOnce
<1>1. Inv /\ [Next]_vars =>
        [\A b \in Batches : phase[b] \in {"running", "done"} => members'[b] = members[b]]_vars
  BY DEF Inv, TypeOK, Next, Ask, Run, Complete, Finish, Leave, vars
<1>2. Inv /\ [Next]_vars =>
        [\A r \in Requests : status[r] \in {"answered", "interrupted"} => status'[r] = status[r]]_vars
  BY DEF Inv, TypeOK, Next, Ask, Run, Complete, Finish, Leave, vars
<1> QED
  BY <1>1, <1>2, Inductive, PTL DEF Spec, FixedOnceRunning, AnsweredOnce

(***************************************************************************)
(* One request and one batch, about which only their types are known.  The *)
(* reference tlapm doesn't use temporal facts below `NEW b \in Batches`.   *)
(***************************************************************************)
CONSTANTS SomeRequest, SomeBatch

ASSUME SomeType == SomeRequest \in Requests /\ SomeBatch \in Batches

InOpen == SomeRequest \in members[SomeBatch] /\ phase[SomeBatch] = "open" /\ status[SomeRequest] = "waiting"
InRunning == SomeRequest \in members[SomeBatch] /\ phase[SomeBatch] = "running" /\ status[SomeRequest] = "waiting"
Waits == status[SomeRequest] = "waiting"

(* Whoever waits in a batch gets an answer or leaves, for any number of batches and requests. *)
THEOREM Liveness == FairSpec => (InOpen \/ InRunning ~> ~Waits)
<1>1. Inv /\ InOpen /\ [Next]_vars => InOpen' \/ InRunning' \/ (~Waits)'
  BY SomeType
     DEF Inv, TypeOK, Next, Ask, Run, Complete, Finish, Leave, vars, InOpen, InRunning, Waits
<1>2. Inv /\ InOpen /\ <<Run(SomeBatch)>>_vars => InRunning'
  BY SomeType DEF Inv, TypeOK, Run, InOpen, InRunning
<1>3. Inv /\ InOpen => ENABLED <<Run(SomeBatch)>>_vars
  BY SomeType, ExpandENABLED DEF Inv, TypeOK, Run, vars, InOpen
<1>4. Inv /\ InRunning /\ [Next]_vars => InRunning' \/ (~Waits)'
  BY SomeType
     DEF Inv, TypeOK, Next, Ask, Run, Complete, Finish, Leave, vars, InRunning, Waits
<1>5. Inv /\ InRunning /\ <<Finish(SomeBatch)>>_vars => (~Waits)'
  BY SomeType DEF Inv, TypeOK, Finish, InRunning, Waits
<1>6. Inv /\ InRunning => ENABLED <<Finish(SomeBatch)>>_vars
  BY SomeType, ExpandENABLED DEF Inv, TypeOK, Finish, vars, InRunning
<1>7. FairSpec => WF_vars(Run(SomeBatch)) /\ WF_vars(Finish(SomeBatch))
  BY SomeType DEF FairSpec
<1> QED
  BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, Inductive, PTL DEF FairSpec, Spec
=============================================================================
