----------------------------- MODULE McpSessions -----------------------------
(* The sessions of an MCP server over HTTP. A new session takes the places of *)
(* idle ones when there are Max of them, and never that of one in use.        *)
EXTENDS Integers, FiniteSets
CONSTANTS Sessions, Max, Limit
ASSUME Types == Max \in Nat \ {0} /\ Limit \in Nat \ {0} /\ 0 \notin Sessions
VARIABLES known, made, ended, serves
vars == <<known, made, ended, serves>>

(* Each of the Limit requests that can run at once serves a session or none (0). *)
Slots == 1..Limit
Busy == {serves[r] : r \in Slots} \ {0}

Init ==
  /\ known = {}
  /\ made = {}
  /\ ended = {}
  /\ serves = [r \in Slots |-> 0]

(* It removes no more than it has to, and all idle ones if that isn't enough. *)
Initialize(r, s, gone) ==
  /\ serves[r] = 0
  /\ s \notin made
  /\ gone \subseteq known \ Busy
  /\ \/ gone = {} /\ Cardinality(known) < Max
     \/ Cardinality(known \ gone) = Max - 1
     \/ gone = known \ Busy /\ Cardinality(known \ gone) >= Max
  /\ known' = (known \ gone) \cup {s}
  /\ made' = made \cup {s}
  /\ serves' = [serves EXCEPT ![r] = s]
  /\ UNCHANGED ended

Post(r, s) ==
  /\ serves[r] = 0
  /\ s \in known
  /\ serves' = [serves EXCEPT ![r] = s]
  /\ UNCHANGED <<known, made, ended>>

Finish(r) ==
  /\ serves[r] # 0
  /\ serves' = [serves EXCEPT ![r] = 0]
  /\ UNCHANGED <<known, made, ended>>

Terminate(s) ==
  /\ s \in known
  /\ known' = known \ {s}
  /\ ended' = ended \cup {s}
  /\ UNCHANGED <<made, serves>>

Next ==
  \/ \E r \in Slots, s \in Sessions, gone \in SUBSET known: Initialize(r, s, gone)
  \/ \E r \in Slots, s \in Sessions: Post(r, s)
  \/ \E r \in Slots: Finish(r)
  \/ \E s \in Sessions: Terminate(s)

Spec == Init /\ [][Next]_vars

Inv ==
  /\ IsFiniteSet(known)
  /\ known \subseteq made
  /\ made \subseteq Sessions
  /\ ended \subseteq made
  /\ ended \cap known = {}
  /\ serves \in [Slots -> Sessions \cup {0}]
  /\ Busy \subseteq known \cup ended
  /\ Cardinality(known) <= Max \/ Cardinality(known) <= Limit

(* A request never loses its session, unless a client ends it. *)
KeepsBusy == \A r \in Slots: serves[r] \in known \cup ended \cup {0}

(* The memory of the server is bounded, however many sessions clients start. *)
Bounded == Cardinality(known) <= Max \/ Cardinality(known) <= Limit

(* A session that is gone never comes back. *)
StaysGone == [][(made \ known) \cap known' = {}]_vars
=============================================================================
