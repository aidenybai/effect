---------------------------- MODULE CacheLookup ----------------------------
(***************************************************************************)
(* How the callers of one key of effect/Cache and effect/ScopedCache share *)
(* a lookup.  waits[l] are the callers that wait for lookup l, and current *)
(* holds the lookup in the cache, if there is one.  A lookup runs until it *)
(* ends or until its last caller is interrupted.                           *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Lookups, Callers

VARIABLES phase, waits, current

vars == <<phase, waits, current>>

Init ==
  /\ phase = [l \in Lookups |-> "new"]
  /\ waits = [l \in Lookups |-> {}]
  /\ current = {}

IsIdle(c) == \A l \in Lookups : c \notin waits[l]

Start(c, l) ==
  /\ IsIdle(c)
  /\ current = {}
  /\ phase[l] = "new"
  /\ phase' = [phase EXCEPT ![l] = "running"]
  /\ waits' = [waits EXCEPT ![l] = {c}]
  /\ current' = {l}

Join(c, l) ==
  /\ IsIdle(c)
  /\ l \in current
  /\ phase[l] = "running"
  /\ waits' = [waits EXCEPT ![l] = @ \cup {c}]
  /\ UNCHANGED <<phase, current>>

Finish(l) ==
  /\ phase[l] = "running"
  /\ phase' = [phase EXCEPT ![l] = "done"]
  /\ waits' = [waits EXCEPT ![l] = {}]
  /\ UNCHANGED current

(* The last caller takes the lookup with it, and out of the cache. *)
Leave(c, l) ==
  /\ c \in waits[l]
  /\ waits' = [waits EXCEPT ![l] = @ \ {c}]
  /\ IF waits[l] = {c}
     THEN phase' = [phase EXCEPT ![l] = "interrupted"] /\ current' = current \ {l}
     ELSE UNCHANGED <<phase, current>>

Invalidate ==
  /\ current' = {}
  /\ UNCHANGED <<phase, waits>>

Next ==
  \/ Invalidate
  \/ \E l \in Lookups :
       \/ Finish(l)
       \/ \E c \in Callers : Start(c, l) \/ Join(c, l) \/ Leave(c, l)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ \A l \in Lookups : WF_vars(Finish(l))

TypeOK ==
  /\ phase \in [Lookups -> {"new", "running", "done", "interrupted"}]
  /\ waits \in [Lookups -> SUBSET Callers]
  /\ current \in SUBSET Lookups

AtMostOneCurrent == \A l, m \in current : l = m

(* A lookup runs exactly while somebody waits for it. *)
NoOrphan == \A l \in Lookups : phase[l] = "running" <=> waits[l] # {}

(* An interrupted lookup never answers a later caller. *)
NothingPoisoned == \A l \in current : phase[l] \in {"running", "done"}

OneLookupEach ==
  \A l, m \in Lookups : l # m => waits[l] \cap waits[m] = {}

Inv == TypeOK /\ AtMostOneCurrent /\ NoOrphan /\ NothingPoisoned /\ OneLookupEach

OneLookupPerKey ==
  [][\A l \in Lookups : phase[l] = "new" /\ phase'[l] # "new" => current = {}]_vars

OnlyAbandonedLookupsStop ==
  [][\A l \in Lookups :
       phase[l] = "running" /\ phase'[l] = "interrupted" => \E c \in Callers : waits[l] = {c}]_vars

EverybodyIsAnswered ==
  \A c \in Callers, l \in Lookups : c \in waits[l] ~> c \notin waits[l]
=============================================================================
