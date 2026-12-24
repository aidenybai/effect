-------------------------------- MODULE Drain --------------------------------
(***************************************************************************)
(* The loop `while (!isEmpty(self)) remove(self, first(self))`.  It ends   *)
(* when each removal takes one entry away, and an entry that iteration     *)
(* shows and removal doesn't find keeps it running forever.                *)
(***************************************************************************)
EXTENDS FiniteSets

CONSTANT Entries

VARIABLE left

Init == left \in {rest \in SUBSET Entries : IsFiniteSet(rest)}

Next == \E entry \in left : left' = left \ {entry}

Spec == Init /\ [][Next]_left /\ WF_left(Next)

TypeOK == left \subseteq Entries /\ IsFiniteSet(left)

Ends == <>(left = {})

Shrinks == left' \subseteq left
=============================================================================
