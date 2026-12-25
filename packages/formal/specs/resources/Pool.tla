-------------------------------- MODULE Pool --------------------------------
(***************************************************************************)
(* effect/Pool: who may hold what, and when.  phase[i] says whether item i *)
(* has been acquired and released, users[i] are the borrowers that use it, *)
(* and broken are the items that were invalidated or have expired, which   *)
(* no longer count towards the size of the pool.                           *)
(*                                                                         *)
(* One turn of the scheduler can do many things (return an item, release   *)
(* it, acquire its replacement and lend that), so Next says what each item *)
(* may do in one turn and which limits hold at the end of it.              *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Items, Users, Max, Concurrency

ASSUME Sizes == Max \in Nat /\ Concurrency \in Nat

VARIABLES phase, users, broken, closed

vars == <<phase, users, broken, closed>>

Phases == {"new", "open", "released"}

Active(p, b) == {i \in Items : p[i] = "open" /\ i \notin b}

(* A pool with a minimum size may start with some of its items. *)
Init ==
  /\ phase \in [Items -> {"new", "open"}]
  /\ users = [i \in Items |-> {}]
  /\ broken = {}
  /\ closed = FALSE
  /\ Cardinality(Active(phase, broken)) <= Max

(* An item is acquired once and released once, after its last borrower. *)
Lifetime(i) ==
  /\ phase[i] = "released" => phase'[i] = "released"
  /\ phase[i] = "open" => phase'[i] # "new"
  /\ phase'[i] # "open" => users'[i] = {}

(* The pool lends only a healthy item, only while it is open, and never more *)
(* often at once than its concurrency allows.                                *)
Lending(i) ==
  /\ users'[i] \subseteq users[i] \/ (~closed /\ i \notin broken)
  /\ Cardinality(users'[i]) <= Concurrency

OneEach == \A i, j \in Items : i # j => users'[i] \cap users'[j] = {}

Next ==
  /\ phase' \in [Items -> Phases]
  /\ users' \in [Items -> SUBSET Users]
  /\ broken' \in SUBSET Items
  /\ closed' \in BOOLEAN
  /\ closed => closed'
  /\ broken \subseteq broken'
  /\ \A i \in Items : Lifetime(i) /\ Lending(i)
  /\ OneEach
  /\ Cardinality(Active(phase', broken')) <= Max

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in [Items -> Phases]
  /\ users \in [Items -> SUBSET Users]
  /\ broken \in SUBSET Items
  /\ closed \in BOOLEAN

NoUseAfterRelease == \A i \in Items : users[i] # {} => phase[i] = "open"

Exclusive == \A i \in Items : Cardinality(users[i]) <= Concurrency

OneItemEach == \A i, j \in Items : i # j => users[i] \cap users[j] = {}

BoundedSize == Cardinality(Active(phase, broken)) <= Max

Inv == TypeOK /\ NoUseAfterRelease /\ Exclusive /\ OneItemEach /\ BoundedSize

ReleasedOnce == [][\A i \in Items : phase[i] = "released" => phase'[i] = "released"]_vars

NoLoanFromClosedPool == [][closed => \A i \in Items : users'[i] \subseteq users[i]]_vars

NoLoanOfBrokenItem == [][\A i \in broken : users'[i] \subseteq users[i]]_vars
=============================================================================
