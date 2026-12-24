-------------------------------- MODULE Drain --------------------------------
(***************************************************************************)
(* The loop `while (!isEmpty(self)) remove(self, first(self))`.  It ends   *)
(* when each removal takes one entry away.  An entry that iteration shows  *)
(* and removal doesn't find would keep it running forever.                 *)
(***************************************************************************)
EXTENDS FiniteSets

CONSTANT Entries

ASSUME EntriesFinite == IsFiniteSet(Entries)

VARIABLES left, running

vars == <<left, running>>

Init == left = {} /\ running = FALSE

Start ==
  /\ ~running
  /\ left' \in SUBSET Entries
  /\ running' = TRUE

RemoveFirst ==
  /\ \E entry \in left : left' = left \ {entry}
  /\ UNCHANGED running

Next == Start \/ RemoveFirst

Spec == Init /\ [][Next]_vars /\ WF_vars(RemoveFirst)

TypeOK ==
  /\ left \subseteq Entries
  /\ running \in BOOLEAN
  /\ ~running => left = {}

Drains == running ~> left = {}
=============================================================================
