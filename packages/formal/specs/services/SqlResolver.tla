----------------------------- MODULE SqlResolver -----------------------------
(* The requests of many fibers become few queries. Requests that wait in one *)
(* transaction, or outside of all, go into one query together. Each request  *)
(* gets the row with its own id, or fails if there is none.                  *)
EXTENDS Naturals

CONSTANTS
  Request,
  Transaction,
  IdOf,         \* the id that a request looks for
  Home,         \* the transaction that a request was made in
  Rows          \* the ids that have a row

ASSUME Types == Home \in [Request -> Transaction]

VARIABLES phase, batches, answer

vars == <<phase, batches, answer>>

Phases == {"new", "waiting", "running", "answered", "interrupted"}
Answers == {"none", "row", "missing"}

Init ==
  /\ phase = [r \in Request |-> "new"]
  /\ batches = {}
  /\ answer = [r \in Request |-> "none"]

Ask(r) ==
  /\ phase[r] = "new"
  /\ phase' = [phase EXCEPT ![r] = "waiting"]
  /\ UNCHANGED <<batches, answer>>

Waiting(t) == {r \in Request: phase[r] = "waiting" /\ Home[r] = t}

Send(t) ==
  /\ Waiting(t) # {}
  /\ batches' = batches \cup {Waiting(t)}
  /\ phase' = [r \in Request |-> IF r \in Waiting(t) THEN "running" ELSE phase[r]]
  /\ UNCHANGED answer

(* The rows of a query arrive, and those of its requests that still run get *)
(* their answers. A request that was interrupted has ended before.          *)
Receive(r) ==
  \E batch \in batches:
    /\ r \in batch
    /\ phase[r] = "running"
    /\ batches' = batches \ {batch}
    /\ phase' = [q \in Request |-> IF q \in batch /\ phase[q] = "running" THEN "answered" ELSE phase[q]]
    /\ answer' = [q \in Request |->
         IF q \in batch /\ phase[q] = "running" THEN IF IdOf[q] \in Rows THEN "row" ELSE "missing" ELSE answer[q]]

Interrupt(r) ==
  /\ phase[r] \in {"new", "waiting", "running"}
  /\ phase' = [phase EXCEPT ![r] = "interrupted"]
  /\ UNCHANGED <<batches, answer>>

(* Nobody waits for the rows any more. *)
Drop ==
  \E batch \in batches:
    /\ \A r \in batch: phase[r] # "running"
    /\ batches' = batches \ {batch}
    /\ UNCHANGED <<phase, answer>>

Next ==
  \/ \E r \in Request: Ask(r) \/ Receive(r) \/ Interrupt(r)
  \/ \E t \in Transaction: Send(t)
  \/ Drop

Spec == Init /\ [][Next]_vars
FairSpec == Spec /\ \A r \in Request: WF_vars(Send(Home[r])) /\ WF_vars(Receive(r))
-----------------------------------------------------------------------------
TypeOK ==
  /\ phase \in [Request -> Phases]
  /\ batches \in SUBSET SUBSET Request
  /\ answer \in [Request -> Answers]

(* A query runs in the transaction of each of its requests. *)
OneTransaction == \A batch \in batches: \A r, q \in batch: Home[r] = Home[q]

(* No request is in two queries, and one that runs has a query. *)
Disjoint == \A a, b \in batches: \A r \in Request: r \in a /\ r \in b => a = b
Sent == \A batch \in batches: \A r \in batch: phase[r] \in {"running", "interrupted"}
Pending == \A r \in Request: phase[r] = "running" => \E batch \in batches: r \in batch

RightAnswer ==
  \A r \in Request:
    answer[r] = IF phase[r] # "answered" THEN "none" ELSE IF IdOf[r] \in Rows THEN "row" ELSE "missing"

Inv == TypeOK /\ OneTransaction /\ Disjoint /\ Sent /\ Pending /\ RightAnswer

Ends == \A r \in Request: phase[r] = "waiting" ~> phase[r] \in {"answered", "interrupted"}
=============================================================================
