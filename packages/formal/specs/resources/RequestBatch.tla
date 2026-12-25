---------------------------- MODULE RequestBatch ----------------------------
(***************************************************************************)
(* How effect/RequestResolver collects the requests of one batch key.      *)
(* status[r] is what the caller of r sees, members[b] are the requests of  *)
(* batch b, and a batch that is open still collects.  A resolver with any  *)
(* collectWhile may run the batch as soon as a request joins, so the model *)
(* leaves that choice open.                                                *)
(***************************************************************************)
CONSTANTS Requests, Batches

VARIABLES status, phase, members

vars == <<status, phase, members>>

Init ==
  /\ status = [r \in Requests |-> "new"]
  /\ phase = [b \in Batches |-> "new"]
  /\ members = [b \in Batches |-> {}]

(* The first request of a batch opens it, and the others join it. *)
Ask(r, b) ==
  /\ status[r] = "new"
  /\ \/ phase[b] = "open"
     \/ phase[b] = "new" /\ \A other \in Batches : phase[other] # "open"
  /\ status' = [status EXCEPT ![r] = "waiting"]
  /\ members' = [members EXCEPT ![b] = @ \cup {r}]
  /\ \/ phase' = [phase EXCEPT ![b] = "open"]
     \/ phase' = [phase EXCEPT ![b] = "running"]

(* The delay is over. *)
Run(b) ==
  /\ phase[b] = "open"
  /\ phase' = [phase EXCEPT ![b] = "running"]
  /\ UNCHANGED <<status, members>>

(* The resolver completes one request while it runs. *)
Complete(r, b) ==
  /\ phase[b] = "running"
  /\ r \in members[b]
  /\ status[r] = "waiting"
  /\ status' = [status EXCEPT ![r] = "answered"]
  /\ UNCHANGED <<phase, members>>

(* The resolver ends. A request that it left out gets a defect as its answer. *)
Finish(b) ==
  /\ phase[b] = "running"
  /\ phase' = [phase EXCEPT ![b] = "done"]
  /\ status' = [r \in Requests |->
                  IF r \in members[b] /\ status[r] = "waiting" THEN "answered" ELSE status[r]]
  /\ UNCHANGED members

(* An interrupted caller leaves an open batch, and the last one closes it. A resolver that runs keeps the request. *)
Leave(r, b) ==
  /\ r \in members[b]
  /\ status[r] = "waiting"
  /\ status' = [status EXCEPT ![r] = "interrupted"]
  /\ IF phase[b] = "open"
     THEN /\ members' = [members EXCEPT ![b] = @ \ {r}]
          /\ phase' = [phase EXCEPT ![b] = IF members[b] = {r} THEN "new" ELSE "open"]
     ELSE UNCHANGED <<phase, members>>

Next ==
  \E b \in Batches :
    \/ Run(b)
    \/ Finish(b)
    \/ \E r \in Requests : Ask(r, b) \/ Complete(r, b) \/ Leave(r, b)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A b \in Batches : WF_vars(Run(b)) /\ WF_vars(Finish(b))

TypeOK ==
  /\ status \in [Requests -> {"new", "waiting", "answered", "interrupted"}]
  /\ phase \in [Batches -> {"new", "open", "running", "done"}]
  /\ members \in [Batches -> SUBSET Requests]

OneOpenBatch == \A a, b \in Batches : phase[a] = "open" /\ phase[b] = "open" => a = b

(* No request is sent twice. *)
OneBatchEach == \A a, b \in Batches : a # b => members[a] \cap members[b] = {}

(* A resolver never runs without a request. *)
NeverEmpty == \A b \in Batches : phase[b] = "new" <=> members[b] = {}

(* A caller that waits is in a batch that will still run or that runs now. *)
NothingLost ==
  \A r \in Requests :
    status[r] = "waiting" => \E b \in Batches : r \in members[b] /\ phase[b] \in {"open", "running"}

(* Whoever left before the batch ran isn't in it. *)
OnlyWanted ==
  \A b \in Batches : phase[b] = "open" => \A r \in members[b] : status[r] = "waiting"

OnlyAsked == \A b \in Batches : \A r \in members[b] : status[r] # "new"

Inv == TypeOK /\ OneOpenBatch /\ OneBatchEach /\ NeverEmpty /\ NothingLost /\ OnlyWanted /\ OnlyAsked

(* A batch that runs keeps its requests. *)
FixedOnceRunning ==
  [][\A b \in Batches : phase[b] \in {"running", "done"} => members'[b] = members[b]]_vars

(* The first answer is the last one. *)
AnsweredOnce ==
  [][\A r \in Requests : status[r] \in {"answered", "interrupted"} => status'[r] = status[r]]_vars

EverybodyIsAnswered == \A r \in Requests : status[r] = "waiting" ~> status[r] # "waiting"
=============================================================================
