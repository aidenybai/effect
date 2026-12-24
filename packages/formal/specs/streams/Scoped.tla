--------------------------------- MODULE Scoped -------------------------------
(***************************************************************************)
(* The resources of a stream.  An outer resource gives two elements, each  *)
(* of which opens a resource of its own that gives Length elements, as     *)
(* with Stream.flatMap.  The run ends behind the last element, or early:   *)
(* the consumer takes only `limit` elements, a pull fails, or the fiber is *)
(* interrupted.                                                            *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Children, Length

ASSUME Constants == Children \in Nat \ {0} /\ Length \in Nat \ {0}

Ids == 1..Children
Total == Children * Length

VARIABLES
  limit,        (* 0 before the start                                      *)
  failure,      (* the element whose pull fails, or 0                      *)
  outer,
  inner,        (* the state of each resource                              *)
  pulled,
  seen,
  failed,
  interrupted,
  result

vars == <<limit, failure, outer, inner, pulled, seen, failed, interrupted, result>>

States == {"new", "open", "closed"}

Init ==
  /\ limit = 0
  /\ failure = 0
  /\ outer = "new"
  /\ inner = [i \in Ids |-> "new"]
  /\ pulled = 0
  /\ seen = 0
  /\ failed = FALSE
  /\ interrupted = FALSE
  /\ result = "none"

Start ==
  /\ limit = 0
  /\ limit' \in 1..(Total + 1)
  /\ failure' \in 0..Total
  /\ UNCHANGED <<outer, inner, pulled, seen, failed, interrupted, result>>

Stops == interrupted \/ failed \/ seen >= limit

OpenOuter ==
  /\ outer = "new"
  /\ outer' = "open"
  /\ UNCHANGED <<inner, pulled, failed>>

(* A child opens its resource only when the one before has closed its own. *)
OpenInner(i) ==
  /\ outer = "open"
  /\ inner[i] = "new"
  /\ pulled = (i - 1) * Length
  /\ \A j \in 1..(i - 1) : inner[j] = "closed"
  /\ inner' = [inner EXCEPT ![i] = "open"]
  /\ UNCHANGED <<outer, pulled, failed>>

(* Nothing pulls for a consumer that has stopped.                          *)
Pull(i) ==
  /\ inner[i] = "open"
  /\ pulled < i * Length
  /\ ~failed
  /\ seen < limit
  /\ IF pulled + 1 = failure
     THEN failed' = TRUE /\ UNCHANGED pulled
     ELSE pulled' = pulled + 1 /\ UNCHANGED failed
  /\ UNCHANGED <<outer, inner>>

CloseInner(i) ==
  /\ inner[i] = "open"
  /\ pulled = i * Length \/ Stops
  /\ inner' = [inner EXCEPT ![i] = "closed"]
  /\ UNCHANGED <<outer, pulled, failed>>

CloseOuter ==
  /\ outer = "open"
  /\ \A i \in Ids : inner[i] /= "open"
  /\ pulled = Total \/ Stops
  /\ outer' = "closed"
  /\ UNCHANGED <<inner, pulled, failed>>

Resource ==
  \/ OpenOuter
  \/ CloseOuter
  \/ \E i \in Ids : OpenInner(i) \/ Pull(i) \/ CloseInner(i)
  \/ UNCHANGED <<outer, inner, pulled, failed>>

(* The run ends only when every resource has closed.                       *)
Finish ==
  \/ UNCHANGED result
  \/ /\ outer' /= "open"
     /\ \A i \in Ids : inner'[i] /= "open"
     /\ \/ result' = "success" /\ ~failed' /\ (seen' = Total \/ seen' >= limit)
        \/ result' = "failure" /\ failed'
        \/ result' = "interrupted" /\ interrupted'

Work ==
  /\ limit > 0
  /\ result = "none"
  /\ UNCHANGED <<limit, failure, interrupted>>
  /\ seen' \in {seen, seen + 1}
  /\ Resource
  /\ seen' <= pulled'
  /\ seen' <= limit
  /\ Finish

Interrupt ==
  /\ limit > 0
  /\ result = "none"
  /\ interrupted' = TRUE
  /\ UNCHANGED <<limit, failure, outer, inner, pulled, seen, failed>>
  /\ Finish

Next == Start \/ Work \/ Interrupt

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ limit \in Nat
  /\ failure \in Nat
  /\ outer \in States
  /\ inner \in [Ids -> States]
  /\ pulled \in Nat
  /\ seen \in Nat
  /\ failed \in BOOLEAN
  /\ interrupted \in BOOLEAN
  /\ result \in {"none", "success", "failure", "interrupted"}

(* A child holds its resource only while the outer one is open.            *)
Nested ==
  /\ outer /= "open" => \A i \in Ids : inner[i] /= "open"
  /\ outer = "new" => \A i \in Ids : inner[i] = "new"

OneAtATime == \A i, j \in Ids : inner[i] = "open" /\ inner[j] = "open" => i = j

InOrder == \A i, j \in Ids : i < j /\ inner[i] /= "closed" => inner[j] = "new"

(* The end of the run leaves nothing open.                                 *)
NothingOpen == result /= "none" =>
  outer /= "open" /\ \A i \in Ids : inner[i] /= "open"

(* The result says why the run ended.                                      *)
Honest ==
  /\ result = "success" => ~failed /\ (seen = Total \/ seen = limit)
  /\ result = "failure" => failed
  /\ result = "interrupted" => interrupted

Counts == seen <= pulled /\ seen <= limit /\ (limit = 0 => result = "none")

Inv == TypeOK /\ Nested /\ OneAtATime /\ InOrder /\ NothingOpen /\ Honest /\ Counts
===============================================================================
