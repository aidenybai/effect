----------------------------- MODULE OtlpDeltas -----------------------------
(***************************************************************************)
(* How effect/observability/OtlpMetrics reports one series with delta     *)
(* temporality. A request carries the difference between the value of the *)
(* series and the value that the collector accepted last. One request is  *)
(* in flight at a time. Metric.remove ends a series, and a later update   *)
(* starts it again from zero.                                             *)
(***************************************************************************)
EXTENDS Integers

VARIABLES
  total,     \* the value of the series now, 0 when it doesn't exist
  accepted,  \* the value in the last request that succeeded
  flying,    \* the value in the request in flight, or None
  ended,     \* what earlier series with this name had reported when they ended
  reported   \* the sum of all differences that the collector accepted

vars == <<total, accepted, flying, ended, reported>>

None == -1

(* A series that a snapshot doesn't have isn't in the request. *)
Difference == IF flying >= accepted THEN flying - accepted ELSE 0

Init == total = 0 /\ accepted = 0 /\ flying = None /\ ended = 0 /\ reported = 0

(* The guard excludes the bug in repros/bugs/schema-otlp-histogram-negative.ts: *)
(* a series starts again only after the collector has accepted its end.         *)
Observe ==
  /\ accepted <= total
  /\ flying <= total
  /\ total' \in Nat
  /\ total' >= total
  /\ UNCHANGED <<accepted, flying, ended, reported>>

Remove ==
  /\ total' = 0
  /\ UNCHANGED <<accepted, flying, ended, reported>>

Send ==
  /\ flying = None
  /\ flying' = total
  /\ UNCHANGED <<total, accepted, ended, reported>>

Accept ==
  /\ flying # None
  /\ reported' = reported + Difference
  /\ ended' = IF flying >= accepted THEN ended ELSE ended + accepted
  /\ accepted' = flying
  /\ flying' = None
  /\ UNCHANGED total

Reject ==
  /\ flying # None
  /\ flying' = None
  /\ UNCHANGED <<total, accepted, ended, reported>>

Next == Observe \/ Remove \/ Send \/ Accept \/ Reject

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ total \in Nat
  /\ accepted \in Nat
  /\ flying \in Nat \cup {None}
  /\ ended \in Nat
  /\ reported \in Nat

(* Nothing is counted twice, and a rejected request is made up for by the next one. *)
CountsOnce == reported = ended + accepted

(* A series is never behind its last report, unless it was removed. *)
MovesForward ==
  /\ accepted <= total \/ total = 0
  /\ flying <= total \/ total = 0
  /\ flying # None => accepted <= flying \/ flying = 0

Inv == TypeOK /\ CountsOnce /\ MovesForward

OnlyGrows == [][reported' >= reported]_vars
=============================================================================
