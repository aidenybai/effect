----------------------------- MODULE IdleTimer -----------------------------
(***************************************************************************)
(* The life of one entry of effect/RcMap with a finite idleTimeToLive.     *)
(* refs counts its borrowers.  The last one to leave sets the deadline and *)
(* starts the timer if none runs.  The timer looks at the entry when it    *)
(* rings: it goes back to sleep when the deadline has moved, ends when the *)
(* entry is in use, and else removes and releases it.  used is when the    *)
(* entry was last used or touched.                                         *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS TTL

ASSUME TTLType == TTL \in Nat /\ TTL > 0

VARIABLES refs, present, live, timer, ringsAt, deadline, used, now

vars == <<refs, present, live, timer, ringsAt, deadline, used, now>>

Init ==
  /\ refs = 1
  /\ present = TRUE
  /\ live = TRUE
  /\ timer = FALSE
  /\ ringsAt = 0
  /\ deadline = 0
  /\ used = 0
  /\ now = 0

Get ==
  /\ present
  /\ refs' = refs + 1
  /\ UNCHANGED <<present, live, timer, ringsAt, deadline, used, now>>

Release ==
  /\ refs > 0
  /\ refs' = refs - 1
  /\ IF refs > 1
     THEN UNCHANGED <<present, live, timer, ringsAt, deadline, used>>
     ELSE IF ~present
     THEN live' = FALSE /\ timer' = FALSE /\ ringsAt' = 0 /\ UNCHANGED <<present, deadline, used>>
     ELSE /\ deadline' = now + TTL
          /\ used' = now
          /\ timer' = TRUE
          /\ ringsAt' = IF timer THEN ringsAt ELSE now + TTL
          /\ UNCHANGED <<present, live>>
  /\ UNCHANGED now

Touch ==
  /\ present
  /\ deadline' = now + TTL
  /\ used' = now
  /\ UNCHANGED <<refs, present, live, timer, ringsAt, now>>

Invalidate ==
  /\ present
  /\ present' = FALSE
  /\ live' = (refs > 0)
  /\ timer' = (refs > 0 /\ timer)
  /\ ringsAt' = IF timer' THEN ringsAt ELSE 0
  /\ UNCHANGED <<refs, deadline, used, now>>

(* Time passes, but not beyond a timer that hasn't rung. *)
Pass(d) ==
  /\ now' = now + d
  /\ timer => now' < ringsAt
  /\ UNCHANGED <<refs, present, live, timer, ringsAt, deadline, used>>

Ring ==
  /\ timer
  /\ now' = ringsAt
  /\ IF deadline > ringsAt
     THEN ringsAt' = deadline /\ UNCHANGED <<present, live, timer>>
     ELSE /\ timer' = FALSE
          /\ present' = (present /\ refs > 0)
          /\ live' = (live /\ refs > 0)
          /\ ringsAt' = 0
  /\ UNCHANGED <<refs, deadline, used>>

Next == Get \/ Release \/ Touch \/ Invalidate \/ Ring \/ \E d \in 1..TTL : Pass(d)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ refs \in Nat
  /\ present \in BOOLEAN
  /\ live \in BOOLEAN
  /\ timer \in BOOLEAN
  /\ ringsAt \in Nat
  /\ deadline \in Nat
  /\ used \in Nat
  /\ now \in Nat

NoUseAfterRelease == refs > 0 => live

(* An entry that nobody uses is in the map, and its timer runs. *)
NoLeak == live /\ refs = 0 => present /\ timer

(* It is released TTL after its last use, no later. *)
InTime == live /\ refs = 0 => now <= used + TTL

Timer == timer => now <= ringsAt /\ ringsAt <= deadline /\ deadline = used + TTL

Inv ==
  /\ TypeOK
  /\ NoUseAfterRelease
  /\ NoLeak
  /\ InTime
  /\ Timer
  /\ present => live
  /\ used <= now

(* And no earlier, unless it is invalidated. *)
NotTooEarly == [][live /\ ~live' /\ present => now' = used + TTL \/ now' = now]_vars

Bound == refs <= 2 /\ now <= 4 * TTL
=============================================================================
