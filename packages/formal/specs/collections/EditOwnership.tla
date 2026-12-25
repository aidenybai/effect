---------------------------- MODULE EditOwnership ----------------------------
(***************************************************************************)
(* How effect/internal/hashMap keeps a transient apart from the versions   *)
(* that share its nodes.  A transient writes into a node when the node     *)
(* carries its edit number.  beginMutation takes the number after the      *)
(* source's own, and raises the number of a source that is open too.       *)
(* `ownNodes` in hashMapSupport.ts checks Inv on the real trees.           *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Maps, Nodes, MaxEdit

ASSUME MaxEditNat == MaxEdit \in Nat

(* The code uses NaN, which equals no edit number. *)
Never == -1

VARIABLES
  tree,   (* the nodes that each map reaches *)
  edit,   (* the edit number of each map *)
  open,   (* whether each map is a transient *)
  stamp,  (* the edit number of each node *)
  data    (* what each node holds *)

vars == <<tree, edit, open, stamp, data>>

Init ==
  /\ tree = [m \in Maps |-> {}]
  /\ edit = [m \in Maps |-> 0]
  /\ open = [m \in Maps |-> FALSE]
  /\ stamp = [n \in Nodes |-> Never]
  /\ data = [n \in Nodes |-> 0]

Fresh == {n \in Nodes : \A m \in Maps : n \notin tree[m]}

Owned(m) == {n \in tree[m] : stamp[n] = edit[m]}

(* set and remove on a transient: write into owned nodes, add new ones, and drop some. *)
Write(m) ==
  /\ open[m]
  /\ \E written \in SUBSET Owned(m), new \in SUBSET Fresh, kept \in SUBSET tree[m] :
       /\ data' = [n \in Nodes |-> IF n \in written \cup new THEN 1 - data[n] ELSE data[n]]
       /\ stamp' = [n \in Nodes |-> IF n \in new THEN edit[m] ELSE stamp[n]]
       /\ tree' = [tree EXCEPT ![m] = kept \cup new]
  /\ UNCHANGED <<edit, open>>

(* set and remove on a persistent map: the result shares nodes with the source. *)
Copy(m, result) ==
  /\ ~open[m]
  /\ \E new \in SUBSET Fresh, kept \in SUBSET tree[m] :
       /\ data' = [n \in Nodes |-> IF n \in new THEN 1 - data[n] ELSE data[n]]
       /\ stamp' = [n \in Nodes |-> IF n \in new THEN Never ELSE stamp[n]]
       /\ tree' = [tree EXCEPT ![result] = kept \cup new]
  /\ edit' = [edit EXCEPT ![result] = edit[m]]
  /\ open' = [open EXCEPT ![result] = FALSE]

Begin(m, result) ==
  /\ tree' = [tree EXCEPT ![result] = tree[m]]
  /\ edit' = [n \in Maps |-> IF n = result \/ (n = m /\ open[m]) THEN edit[m] + 1 ELSE edit[n]]
  /\ open' = [open EXCEPT ![result] = TRUE]
  /\ UNCHANGED <<stamp, data>>

End(m) ==
  /\ open' = [open EXCEPT ![m] = FALSE]
  /\ UNCHANGED <<tree, edit, stamp, data>>

Next ==
  \E m \in Maps :
    \/ Write(m)
    \/ End(m)
    \/ \E result \in Maps : Copy(m, result) \/ Begin(m, result)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ tree \in [Maps -> SUBSET Nodes]
  /\ edit \in [Maps -> Nat]
  /\ open \in [Maps -> BOOLEAN]
  /\ stamp \in [Nodes -> Nat \cup {Never}]
  /\ data \in [Nodes -> Int]

NoLaterStamp == \A m \in Maps : \A n \in tree[m] : stamp[n] <= edit[m]

OwnedByOne ==
  \A m, other \in Maps : open[m] /\ m # other => \A n \in tree[m] \cap tree[other] : stamp[n] # edit[m]

Inv == TypeOK /\ NoLaterStamp /\ OwnedByOne

(* A step that isn't a write into a map leaves every node of that map as it is. *)
Isolated ==
  \A m \in Maps :
    \/ open[m] /\ Write(m)
    \/ tree'[m] # tree[m]
    \/ \A n \in tree[m] : data'[n] = data[n]

Bounded == \A m \in Maps : edit[m] <= MaxEdit
=============================================================================
