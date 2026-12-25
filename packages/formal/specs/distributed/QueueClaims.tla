----------------------------- MODULE QueueClaims -----------------------------
(***************************************************************************)
(* One element in the Redis and SQL stores of                              *)
(* effect/persistence/PersistedQueue. A worker holds a claim that nobody   *)
(* had before. Its lock can lapse at any moment, because the worker        *)
(* crashed, paused or lost its connection, and a reset then puts the       *)
(* element back. The old worker may still finish later. Every settlement   *)
(* names its claim, and the store ignores one that is not current.         *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Workers, MaxAttempts

ASSUME Types == MaxAttempts \in Nat /\ MaxAttempts >= 1

VARIABLES status, claim, issued, attempts, held, successes

vars == <<status, claim, issued, attempts, held, successes>>

Init ==
  /\ status = "pending"
  /\ claim = 0
  /\ issued = 0
  /\ attempts = 0
  /\ held = [w \in Workers |-> 0]
  /\ successes = {}

(*
 A take that is interrupted before its finalizer is added keeps its claim and goes on renewing it, which this spec
 leaves out: repros/bugs/distributed-persisted-queue-sql-loses-element.ts
*)
Take(w) ==
  /\ status = "pending" /\ held[w] = 0
  /\ status' = "processing"
  /\ issued' = issued + 1
  /\ claim' = issued + 1
  /\ attempts' = attempts + 1
  /\ held' = [held EXCEPT ![w] = issued + 1]
  /\ UNCHANGED successes

Recover ==
  /\ status = "processing"
  /\ status' = IF attempts >= MaxAttempts THEN "failed" ELSE "pending"
  /\ claim' = 0
  /\ UNCHANGED <<issued, attempts, held, successes>>

Settle(w, next, count) ==
  /\ IF claim = held[w]
       THEN status' = next /\ attempts' = count /\ claim' = 0
       ELSE UNCHANGED <<status, attempts, claim>>
  /\ held' = [held EXCEPT ![w] = 0]
  /\ UNCHANGED issued

Succeed(w) ==
  /\ held[w] # 0
  /\ successes' = successes \cup {held[w]}
  /\ Settle(w, "completed", attempts)

Fail(w) ==
  /\ held[w] # 0
  /\ Settle(w, IF attempts >= MaxAttempts THEN "failed" ELSE "pending", attempts)
  /\ UNCHANGED successes

Interrupt(w) ==
  /\ held[w] # 0
  /\ Settle(w, "pending", attempts - 1)
  /\ UNCHANGED successes

Crash(w) ==
  /\ held' = [held EXCEPT ![w] = 0]
  /\ UNCHANGED <<status, claim, issued, attempts, successes>>

Next == Recover \/ \E w \in Workers : Take(w) \/ Succeed(w) \/ Fail(w) \/ Interrupt(w) \/ Crash(w)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ status \in {"pending", "processing", "completed", "failed"}
  /\ issued \in Nat
  /\ claim \in 0..issued
  /\ attempts \in 0..MaxAttempts
  /\ held \in [Workers -> 0..issued]
  /\ successes \subseteq 1..issued

(* Exactly the element that is being processed has a current claim. *)
Claimed == claim # 0 <=> status = "processing"

(* Two workers never hold the same claim, so at most one can settle. *)
OneClaimant == \A v, w \in Workers : held[v] # 0 /\ held[v] = held[w] => v = w

(* A pending element has an attempt left, so it is delivered again. *)
CanBeTaken ==
  /\ status = "pending" => attempts < MaxAttempts
  /\ status = "processing" => attempts >= 1

(* The element is acknowledged only after a handler succeeded. *)
AtLeastOnce == status = "completed" => successes # {}

Inv == TypeOK /\ Claimed /\ OneClaimant /\ CanBeTaken /\ AtLeastOnce

(* A late worker changes nothing: what ended stays as it is. *)
EndIsFinal == [][(status \in {"completed", "failed"}) => status' = status]_vars

Short == issued <= 5
===============================================================================
