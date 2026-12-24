----------------------------- MODULE FixedWindow -----------------------------
(***************************************************************************)
(* The fixed window of effect/persistence/RateLimiter for one key. With    *)
(* onExceeded "fail" a window opens at its first grant and lasts Window.   *)
(* With onExceeded "delay" the n-th request since the counter was empty    *)
(* starts in slot (n - 1) div Limit, and every slot lasts Window.          *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Limit, Window

ASSUME Bounds == Limit \in Nat /\ Limit >= 1 /\ Window \in Nat /\ Window >= 1

VARIABLES now, count, until, delayed, slot, inSlot

vars == <<now, count, until, delayed, slot, inSlot>>

Init ==
  /\ now = 0
  /\ count = 0
  /\ until = 0
  /\ delayed = 0
  /\ slot = 0
  /\ inSlot = 0

Tick == now' = now + 1 /\ UNCHANGED <<count, until, delayed, slot, inSlot>>

(* A request of n tokens. *)
Grant(n) ==
  /\ LET used == IF until <= now THEN 0 ELSE count
     IN  /\ used + n <= Limit
         /\ count' = used + n
         /\ until' = IF until <= now THEN now + Window ELSE until
  /\ UNCHANGED <<now, delayed, slot, inSlot>>

(* A request that waits instead. inSlot counts the requests that start in the newest slot. *)
Delay ==
  /\ delayed' = delayed + 1
  /\ IF inSlot = Limit
       THEN slot' = slot + 1 /\ inSlot' = 1
       ELSE slot' = slot /\ inSlot' = inSlot + 1
  /\ UNCHANGED <<now, count, until>>

Next == Tick \/ (\E n \in 1..Limit : Grant(n)) \/ Delay

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ now \in Nat
  /\ count \in 0..Limit
  /\ until \in Nat /\ until <= now + Window
  /\ delayed \in Nat
  /\ slot \in Nat
  /\ inSlot \in 0..Limit

NeverExceeds == count <= Limit /\ inSlot <= Limit

(* The slot of the newest request is the one the source computes. *)
SlotIsQuotient ==
  /\ delayed = slot * Limit + inSlot
  /\ delayed > 0 => inSlot >= 1

Inv == TypeOK /\ SlotIsQuotient

(* The count starts again only after the whole window. *)
WholeWindow == [][count' < count => until <= now]_vars

Short == now <= 5 /\ delayed <= 5
===============================================================================
