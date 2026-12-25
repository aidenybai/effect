------------------------------ MODULE RefCount ------------------------------
(***************************************************************************)
(* What RcRef, RcMap, LayerRef and LayerMap promise about one shared       *)
(* resource and its replacements.  phase[r] says whether r is acquired and *)
(* released, holds[r] are the users that have a reference to it, and stale *)
(* are the resources that were invalidated, that expired or whose owner    *)
(* closed.  Next says what each resource may do in one turn.               *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Resources, Users

VARIABLES phase, holds, stale, closed

vars == <<phase, holds, stale, closed>>

Phases == {"new", "live", "released"}

Init ==
  /\ phase = [r \in Resources |-> "new"]
  /\ holds = [r \in Resources |-> {}]
  /\ stale = {}
  /\ closed = FALSE

(* A resource is released once, and while the owner is open only when nobody *)
(* holds it.  A released resource can't come back as the current one.        *)
Lifetime(r) ==
  /\ phase[r] = "released" => phase'[r] = "released"
  /\ phase[r] = "live" => phase'[r] # "new"
  /\ phase'[r] = "released" => (holds'[r] = {} \/ closed') /\ r \in stale'

(* A closed owner gives a resource only to those who waited for it before. *)
Sharing(r) ==
  \/ holds'[r] \subseteq holds[r]
  \/ phase'[r] = "live" /\ (closed => phase[r] = "new")

(* Everybody who comes while a resource is current shares it. *)
OneCurrent ==
  \A r, s \in Resources :
    phase'[r] = "live" /\ phase'[s] = "live" /\ r \notin stale' /\ s \notin stale' => r = s

Next ==
  /\ phase' \in [Resources -> Phases]
  /\ holds' \in [Resources -> SUBSET Users]
  /\ stale' \in SUBSET Resources
  /\ closed' \in BOOLEAN
  /\ closed => closed'
  /\ stale \subseteq stale'
  /\ \A r \in Resources : Lifetime(r) /\ Sharing(r)
  /\ OneCurrent

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ phase \in [Resources -> Phases]
  /\ holds \in [Resources -> SUBSET Users]
  /\ stale \in SUBSET Resources
  /\ closed \in BOOLEAN

NoUseAfterRelease ==
  ~closed => \A r \in Resources : holds[r] # {} => phase[r] = "live"

Shared ==
  \A r, s \in Resources :
    phase[r] = "live" /\ phase[s] = "live" /\ r \notin stale /\ s \notin stale => r = s

ReleasedIsStale == \A r \in Resources : phase[r] = "released" => r \in stale

Untouched == \A r \in Resources : phase[r] = "new" => holds[r] = {}

Inv == TypeOK /\ NoUseAfterRelease /\ Shared /\ ReleasedIsStale /\ Untouched

ReleasedOnce == [][\A r \in Resources : phase[r] = "released" => phase'[r] = "released"]_vars

NobodyJoinsClosedOwner ==
  [][closed => \A r \in Resources : phase[r] # "new" => holds'[r] \subseteq holds[r]]_vars
=============================================================================
