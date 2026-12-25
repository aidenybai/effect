------------------------------- MODULE RpcPing --------------------------------
(* How an RPC client finds out that its connection is dead. Every Interval it *)
(* sends a ping, unless one is unanswered and nothing came for Timeout.       *)
EXTENDS Integers

CONSTANTS Interval, Timeout

ASSUME Times == Interval \in Nat \ {0} /\ Timeout \in Nat

VARIABLES
  now,
  next,       \* when the timer fires
  lastSeen,   \* when the last frame came
  isAwaiting, \* a ping was sent since
  isDead

vars == <<now, next, lastSeen, isAwaiting, isDead>>

Init ==
  /\ now = 0
  /\ next = Interval
  /\ lastSeen = 0
  /\ isAwaiting = FALSE
  /\ isDead = FALSE

Tick ==
  /\ ~isDead
  /\ now' = next
  /\ next' = next + Interval
  /\ IF isAwaiting /\ next - lastSeen > Timeout
       THEN isDead' = TRUE /\ UNCHANGED isAwaiting
       ELSE isAwaiting' = TRUE /\ UNCHANGED isDead
  /\ UNCHANGED lastSeen

(* Any frame counts, not only an answer to the ping. *)
Frame ==
  /\ ~isDead
  /\ \E time \in now..next: now' = time /\ lastSeen' = time
  /\ isAwaiting' = FALSE
  /\ UNCHANGED <<next, isDead>>

Next == Tick \/ Frame

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
Longest == IF Timeout > Interval THEN Timeout ELSE Interval

TypeOK ==
  /\ now \in Nat /\ next \in Nat /\ lastSeen \in Nat
  /\ isAwaiting \in BOOLEAN /\ isDead \in BOOLEAN

Inv ==
  /\ TypeOK
  /\ lastSeen <= now /\ now <= next /\ next <= now + Interval
  /\ ~isDead /\ ~isAwaiting => next <= lastSeen + Interval
  /\ ~isDead => next <= lastSeen + Longest + Interval
  /\ isDead => now > lastSeen + Timeout /\ now <= lastSeen + Longest + Interval

(* A connection that answers in time stays. *)
OnlySilent == isDead => now - lastSeen > Timeout

(* A silent one doesn't stay for long. *)
FoundInTime == ~isDead => now - lastSeen <= Longest + Interval
-----------------------------------------------------------------------------
(* For the model checker *)
Bound == now <= 12
=============================================================================
