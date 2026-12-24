---------------------------- MODULE AtomRegistry ----------------------------
(***************************************************************************)
(* effect/reactivity/AtomRegistry, for any graph of atoms.  value holds    *)
(* the atoms that are valid; a stale atom has no value here.  One step is  *)
(* one public call: it writes to some sources, some atoms run, and the     *)
(* other atoms that depend on a change go stale.                           *)
(***************************************************************************)
CONSTANTS Nodes, Sources, Parents, Values, Compute(_, _)

ASSUME GraphType ==
  /\ Sources \subseteq Nodes
  /\ Parents \in [Nodes -> SUBSET Nodes]
  /\ \A s \in Sources : Parents[s] = {}

VARIABLE value

Cached == UNION {[valid -> Values] : valid \in SUBSET Nodes}

Inputs(n, values) == [p \in Parents[n] |-> values[p]]

Init == value \in [{} -> Values]

(***************************************************************************)
(* An atom that keeps its value without running has only parents that kept *)
(* theirs, so nothing stays valid after a change.                          *)
(***************************************************************************)
Update(run, next) ==
  /\ value' = next
  /\ run \subseteq DOMAIN next
  /\ DOMAIN next \subseteq DOMAIN value \cup run
  /\ \A n \in DOMAIN next : Parents[n] \subseteq DOMAIN next
  /\ \A n \in run \ Sources : next[n] = Compute(n, Inputs(n, next))
  /\ \A n \in DOMAIN next \ run :
       /\ next[n] = value[n]
       /\ \A p \in Parents[n] : p \in DOMAIN value /\ next[p] = value[p]

(* An atom that nobody uses loses its node.                                *)
Dispose(removed) ==
  /\ \A n \in DOMAIN value \ removed : Parents[n] \cap removed = {}
  /\ value' = [n \in DOMAIN value \ removed |-> value[n]]

Next ==
  \/ \E run \in SUBSET Nodes, next \in Cached : Update(run, next)
  \/ \E removed \in SUBSET Nodes : Dispose(removed)

Spec == Init /\ [][Next]_value

TypeOK == value \in Cached

(* Every value that a read returns is the one its dependencies give now.   *)
Fresh ==
  \A n \in DOMAIN value :
    /\ Parents[n] \subseteq DOMAIN value
    /\ n \notin Sources => value[n] = Compute(n, Inputs(n, value))

Inv == TypeOK /\ Fresh
=============================================================================
