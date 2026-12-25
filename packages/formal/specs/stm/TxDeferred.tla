------------------------------ MODULE TxDeferred ------------------------------
(***************************************************************************)
(* TxDeferred.  Any number of fibers complete it, any number wait for it.  *)
(***************************************************************************)
CONSTANTS Fibers, Values, Unset

ASSUME UnsetIsNoValue == Unset \notin Values

VARIABLES value, waiting, got

vars == <<value, waiting, got>>

Init ==
  /\ value = Unset
  /\ waiting = {}
  /\ got = [f \in Fibers |-> Unset]

(* Only the first completion counts. *)
Complete(v) ==
  /\ value = Unset
  /\ value' = v
  /\ UNCHANGED <<waiting, got>>

Await(f) ==
  /\ got[f] = Unset
  /\ waiting' = waiting \cup {f}
  /\ UNCHANGED <<value, got>>

Return(f) ==
  /\ f \in waiting
  /\ value # Unset
  /\ waiting' = waiting \ {f}
  /\ got' = [got EXCEPT ![f] = value]
  /\ UNCHANGED value

Interrupt(f) ==
  /\ f \in waiting
  /\ waiting' = waiting \ {f}
  /\ UNCHANGED <<value, got>>

Next ==
  \/ \E v \in Values : Complete(v)
  \/ \E f \in Fibers : Await(f) \/ Return(f) \/ Interrupt(f)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A f \in Fibers : WF_vars(Return(f))

TypeOK ==
  /\ value \in Values \cup {Unset}
  /\ waiting \in SUBSET Fibers
  /\ got \in [Fibers -> Values \cup {Unset}]

(* Every fiber gets the value of the first completion. *)
Agreement == \A f \in Fibers : got[f] \in {Unset, value}

Inv == TypeOK /\ Agreement

SetOnce == [][value # Unset => value' = value]_vars

Ready(f) == value # Unset /\ f \in waiting

WakesUp == \A f \in Fibers : Ready(f) ~> ~Ready(f)
=============================================================================
