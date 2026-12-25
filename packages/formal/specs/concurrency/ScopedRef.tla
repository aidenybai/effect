------------------------------ MODULE ScopedRef ------------------------------
(***************************************************************************)
(* effect/ScopedRef and effect/Resource. Each `set` or `refresh` acquires  *)
(* a new generation, releases the current one and then puts the new one in *)
(* its place. The scope that owns the ref can close at any time.           *)
(*                                                                         *)
(*   isOpen    whether the owner's scope is open                           *)
(*   current   the generation that the ref holds                           *)
(*   incoming  the generation that a `set` brings in, or None              *)
(*   live      generations that were acquired and not released             *)
(*   released  generations that were released                              *)
(*   failed    generations whose acquisition failed                        *)
(***************************************************************************)
EXTENDS Naturals

CONSTANT Generations

ASSUME ConstantTypes == Generations \subseteq Nat \ {0}

VARIABLES isOpen, current, incoming, live, released, failed

vars == <<isOpen, current, incoming, live, released, failed>>

None == 0

Used == {current, incoming} \cup live \cup released \cup failed

(* The first generation is there before the ref is. *)
Init ==
  /\ isOpen = TRUE /\ current \in Generations /\ incoming = None
  /\ live = {current} /\ released = {} /\ failed = {}

(* A `set` starts, after the ones before it. Once the owner is closed, those *)
(* may have given up at any time.                                           *)
Begin(g) ==
  /\ incoming = None \/ (~isOpen /\ incoming \in live \cup released)
  /\ g \notin Used
  /\ incoming' = g
  /\ UNCHANGED <<isOpen, current, live, released, failed>>

Acquire ==
  /\ incoming # None /\ incoming \notin live \cup released
  /\ live' = live \cup {incoming}
  /\ UNCHANGED <<isOpen, current, incoming, released, failed>>

(* The acquisition fails, and the ref keeps what it has. *)
Fail ==
  /\ incoming # None /\ incoming \notin live \cup released
  /\ failed' = failed \cup {incoming}
  /\ incoming' = None
  /\ UNCHANGED <<isOpen, current, live, released>>

(* The new generation takes the place of the current one, also while the      *)
(* owner's scope closes something that comes before the ref.                 *)
Replace ==
  /\ incoming \in live
  /\ live' = live \ {current}
  /\ released' = released \cup {current}
  /\ current' = incoming /\ incoming' = None
  /\ UNCHANGED <<isOpen, failed>>

Close ==
  /\ isOpen /\ isOpen' = FALSE
  /\ UNCHANGED <<current, incoming, live, released, failed>>

Free(g) ==
  /\ ~isOpen /\ g \in live
  /\ live' = live \ {g}
  /\ released' = released \cup {g}
  /\ UNCHANGED <<isOpen, current, failed>>

(* Once the owner is closed, everything is released. *)
Release(g) == Free(g) /\ UNCHANGED incoming

(* A `set` that runs when the owner closes doesn't change the ref. It may    *)
(* give up in the step of the release that it waited for.                    *)
ReleaseAndGiveUp(g) == Free(g) /\ incoming' = None

GiveUp ==
  /\ ~isOpen /\ incoming \in live \cup released
  /\ incoming' = None
  /\ UNCHANGED <<isOpen, current, live, released, failed>>

Next ==
  \/ \E g \in Generations : Begin(g) \/ Release(g) \/ ReleaseAndGiveUp(g)
  \/ Acquire \/ Fail \/ Replace \/ Close \/ GiveUp

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(Replace) /\ \A g \in Generations : WF_vars(Release(g))

-----------------------------------------------------------------------------

TypeOK ==
  /\ isOpen \in BOOLEAN
  /\ current \in Generations
  /\ incoming \in Generations \cup {None}
  /\ live \subseteq Generations /\ released \subseteq Generations /\ failed \subseteq Generations

(* While the owner is open, the ref holds a live generation and no other one *)
(* is live, except for the one that is about to replace it.                  *)
HoldsLive ==
  /\ isOpen => current \in live /\ live \subseteq {current, incoming}
  /\ current \in live \cup released

NeverReleasedTwice == live \cap released = {} /\ failed \cap (live \cup released) = {}

IncomingIsNew == incoming # None => incoming # current /\ incoming \notin failed /\ (isOpen => incoming \notin released)

Inv == TypeOK /\ HoldsLive /\ NeverReleasedTwice /\ IncomingIsNew

(* The ref never goes back to an older generation or to one that failed, and *)
(* what it held has been released when it moves on.                          *)
MovesOn == [][current' # current => current \in released' /\ current' \in live']_vars

(* Whatever was replaced or left at the end is released. *)
Doomed(g) == g \in live /\ (~isOpen \/ (g = current /\ incoming \in live))

ReleasesAll == \A g \in Generations : Doomed(g) ~> g \in released
=============================================================================
