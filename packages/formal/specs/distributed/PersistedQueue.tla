---------------------------- MODULE PersistedQueue ----------------------------
(***************************************************************************)
(* effect/persistence/PersistedQueue: elements with an id, workers that    *)
(* take one element each, and an acknowledgement when the handler ends.    *)
(* A worker crash is the same step as an interrupt here, except that the   *)
(* attempt stays counted; QueueClaims.tla covers the lock that makes a     *)
(* crash visible.                                                          *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Elements, Workers, MaxAttempts, Nobody

ASSUME MaxAttemptsPos == MaxAttempts \in Nat /\ MaxAttempts >= 1
ASSUME NobodyIsNoElement == Nobody \notin Elements

VARIABLES status, attempts, holds

vars == <<status, attempts, holds>>

Done == {"completed", "failed"}

Init ==
  /\ status = [e \in Elements |-> "absent"]
  /\ attempts = [e \in Elements |-> 0]
  /\ holds = [w \in Workers |-> Nobody]

Offer(e) ==
  /\ status[e] = "absent"
  /\ status' = [status EXCEPT ![e] = "pending"]
  /\ UNCHANGED <<attempts, holds>>

(* An offer with deduplicate "untilExecuted" of an id that is done. *)
OfferAgain(e) ==
  /\ status[e] \in Done
  /\ status' = [status EXCEPT ![e] = "pending"]
  /\ attempts' = [attempts EXCEPT ![e] = 0]
  /\ UNCHANGED holds

Take(w, e) ==
  /\ holds[w] = Nobody
  /\ status[e] = "pending"
  /\ attempts[e] < MaxAttempts
  /\ status' = [status EXCEPT ![e] = "processing"]
  /\ attempts' = [attempts EXCEPT ![e] = @ + 1]
  /\ holds' = [holds EXCEPT ![w] = e]

Settle(w, next) ==
  /\ holds[w] # Nobody
  /\ status' = [status EXCEPT ![holds[w]] = next]
  /\ holds' = [holds EXCEPT ![w] = Nobody]

Succeed(w) == Settle(w, "completed") /\ UNCHANGED attempts

Fail(w) ==
  /\ Settle(w, IF attempts[holds[w]] >= MaxAttempts THEN "failed" ELSE "pending")
  /\ UNCHANGED attempts

(* The stored payload does not decode. *)
DeadLetter(w) == Settle(w, "failed") /\ UNCHANGED attempts

Interrupt(w) ==
  /\ Settle(w, "pending")
  /\ attempts' = [attempts EXCEPT ![holds[w]] = @ - 1]

Next ==
  \/ \E e \in Elements : Offer(e) \/ OfferAgain(e)
  \/ \E w \in Workers :
       \/ \E e \in Elements : Take(w, e)
       \/ Succeed(w) \/ Fail(w) \/ DeadLetter(w) \/ Interrupt(w)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ status \in [Elements -> {"absent", "pending", "processing"} \cup Done]
  /\ attempts \in [Elements -> 0..MaxAttempts]
  /\ holds \in [Workers -> Elements \cup {Nobody}]

(* At most one worker runs the handler of an element. *)
OneHolder ==
  \A v, w \in Workers : holds[v] # Nobody /\ holds[v] = holds[w] => v = w

(* An element that is not done is in the queue or with a worker. *)
NeverLost ==
  \A e \in Elements : status[e] = "processing" <=> \E w \in Workers : holds[w] = e

(* A pending element can always be taken again. *)
CanBeTaken ==
  \A e \in Elements : status[e] = "pending" => attempts[e] < MaxAttempts

HeldWasTaken ==
  \A w \in Workers : holds[w] # Nobody => attempts[holds[w]] >= 1

FreshIsZero ==
  \A e \in Elements : status[e] = "absent" => attempts[e] = 0

Inv == TypeOK /\ OneHolder /\ NeverLost /\ CanBeTaken /\ HeldWasTaken /\ FreshIsZero

(* Only an acknowledgement or a final failure ends an element. *)
OnlyDoneByWorker ==
  [][\A e \in Elements : status[e] \notin Done /\ status'[e] \in Done => status[e] = "processing"]_vars
===============================================================================
