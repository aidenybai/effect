----------------------------- MODULE TokenBucket -----------------------------
(***************************************************************************)
(* The token bucket of effect/persistence/RateLimiter with onExceeded      *)
(* "fail". A request first refills one token for each whole Refill since   *)
(* lastRefill. Mark starts to count the grants at an arbitrary moment, so  *)
(* a bound on granted is a bound for every interval.                       *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Limit, Refill

ASSUME Bounds == Limit \in Nat /\ Limit >= 1 /\ Refill \in Nat /\ Refill >= 1

VARIABLES now, tokens, lastRefill, mark, granted

vars == <<now, tokens, lastRefill, mark, granted>>

Init ==
  /\ now = 0
  /\ tokens = Limit
  /\ lastRefill = 0
  /\ mark = 0
  /\ granted = 0

Tick == now' = now + 1 /\ UNCHANGED <<tokens, lastRefill, mark, granted>>

Mark == mark' = now /\ granted' = 0 /\ UNCHANGED <<now, tokens, lastRefill>>

(* add is floor((now - lastRefill) / Refill), stated without a division. *)
Request(n, add) ==
  /\ add * Refill <= now - lastRefill
  /\ now - lastRefill < (add + 1) * Refill
  /\ LET filled == IF tokens + add >= Limit THEN Limit ELSE tokens + add
         base == IF filled >= Limit THEN now ELSE lastRefill + add * Refill
     IN  /\ lastRefill' = base
         /\ IF filled >= n
              THEN tokens' = filled - n /\ granted' = granted + n
              ELSE tokens' = filled /\ UNCHANGED granted
  /\ UNCHANGED <<now, mark>>

Next ==
  \/ Tick
  \/ Mark
  \/ \E n \in 1..Limit, add \in 0..(now - lastRefill) : Request(n, add)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ now \in Nat
  /\ tokens \in 0..Limit
  /\ lastRefill \in 0..now
  /\ mark \in 0..now
  /\ granted \in Nat

Budget ==
  \/ granted = 0
  \/ (granted + tokens) * Refill < Limit * Refill + (lastRefill - mark) + Refill

Inv == TypeOK /\ Budget

(* In every interval: the size of the bucket and one more for each started Refill. *)
NeverExceeds == granted * Refill < Limit * Refill + (now - mark) + Refill

Short == now <= 7
===============================================================================
