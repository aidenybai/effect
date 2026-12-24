------------------------- MODULE SemaphoreRequests --------------------------
(***************************************************************************)
(* effect/Semaphore for requests of any size, with resize, releaseAll,     *)
(* takeIfAvailable and interruption. Requests are numbered as they arrive. *)
(*                                                                         *)
(*   permits    the current size of the semaphore                          *)
(*   taken      the counter that the implementation keeps                  *)
(*   need[r]    the permits that request r asks for                        *)
(*   waiting    requests that wait                                         *)
(*   holding    requests that were served and not released yet             *)
(*   forgiven   permits that releaseAll gave back for running holders      *)
(*   wake       a task that serves the waiting requests is scheduled       *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS MaxPermits, MaxNeed, MaxRequests

ASSUME ConstantTypes == MaxPermits \in Nat /\ MaxNeed \in Nat /\ MaxRequests \in Nat

VARIABLES permits, taken, need, waiting, holding, forgiven, wake

vars == <<permits, taken, need, waiting, holding, forgiven, wake>>

Requests == DOMAIN need

Units(R) == {u \in R \X (1..MaxNeed) : u[2] <= need[u[1]]}

FitsIn(n) == taken + n <= permits

SomeoneFits == \E r \in waiting : FitsIn(need[r])

Init ==
  /\ permits \in 0..MaxPermits
  /\ taken = 0
  /\ need = <<>>
  /\ waiting = {} /\ holding = {}
  /\ forgiven = 0
  /\ wake = FALSE

(* Whoever makes room, or stops waiting, lets the others know. *)
Rouse == wake' \in BOOLEAN /\ (waiting' # {} => wake')

Arrive(r, n) ==
  /\ r \notin Requests
  /\ need' = [q \in Requests \cup {r} |-> IF q = r THEN n ELSE need[q]]

(* A request that fits is served at once, unless one that waits fits too. *)
Take(r, n) ==
  /\ Arrive(r, n)
  /\ IF FitsIn(n) /\ ~SomeoneFits
     THEN taken' = taken + n /\ holding' = holding \cup {r} /\ waiting' = waiting
     ELSE taken' = taken /\ holding' = holding /\ waiting' = waiting \cup {r}
  /\ UNCHANGED <<permits, forgiven, wake>>

TakeIfAvailable(r, n) ==
  /\ Arrive(r, n)
  /\ FitsIn(n)
  /\ taken' = taken + n
  /\ holding' = holding \cup {r}
  /\ UNCHANGED <<permits, waiting, forgiven, wake>>

(***************************************************************************)
(* Serves requests in the order of arrival, except that a request which    *)
(* doesn't fit is overtaken by smaller ones.                               *)
(***************************************************************************)
Serve(S) ==
  /\ wake
  /\ wake' \in BOOLEAN
  /\ waiting' = waiting \ S
  /\ holding' = holding \cup S
  /\ taken' = taken + Cardinality(Units(S))
  /\ S # {} => taken' <= permits
  /\ \A r \in waiting \ S : taken' + need[r] > permits
  /\ \A r \in waiting \ S, s \in S : r < s => need[s] < need[r]
  /\ UNCHANGED <<permits, need, forgiven>>

Abandon(r) ==
  /\ r \in waiting
  /\ waiting' = waiting \ {r}
  /\ UNCHANGED <<permits, taken, need, holding, forgiven>>
  /\ Rouse

Release(r) ==
  /\ r \in holding
  /\ holding' = holding \ {r}
  /\ taken' = taken - need[r]
  /\ UNCHANGED <<permits, need, waiting, forgiven>>
  /\ Rouse

ReleaseAll ==
  /\ taken' = 0
  /\ forgiven' = Cardinality(Units(holding))
  /\ UNCHANGED <<permits, need, waiting, holding>>
  /\ Rouse

Resize(p) ==
  /\ permits' = p
  /\ UNCHANGED <<taken, need, waiting, holding, forgiven>>
  /\ IF taken > p THEN wake' = wake ELSE Rouse

Next ==
  \/ \E n \in 0..MaxNeed :
       /\ Cardinality(Requests) < MaxRequests
       /\ \/ Take(Cardinality(Requests) + 1, n)
          \/ TakeIfAvailable(Cardinality(Requests) + 1, n)
  \/ \E S \in SUBSET waiting : Serve(S)
  \/ \E r \in waiting : Abandon(r)
  \/ \E r \in holding : Release(r)
  \/ ReleaseAll
  \/ \E p \in 0..MaxPermits : Resize(p)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(\E S \in SUBSET waiting : Serve(S))

-----------------------------------------------------------------------------

TypeOK ==
  /\ permits \in Nat /\ taken \in Int /\ forgiven \in Int
  /\ IsFiniteSet(Requests) /\ Requests \subseteq Nat
  /\ need \in [Requests -> 0..MaxNeed]
  /\ waiting \subseteq Requests /\ holding \subseteq Requests
  /\ waiting \cap holding = {}
  /\ wake \in BOOLEAN

(* The counter is what the holders hold, less what releaseAll gave back. *)
CountsHolders == taken = Cardinality(Units(holding)) - forgiven

(* No request that fits is overlooked. *)
NobodyOverlooked == SomeoneFits => wake

Inv == TypeOK /\ CountsHolders /\ NobodyOverlooked

(* Only a resize brings the counter above the size, and then it can't grow. *)
NeverOverdraws == [][taken' > permits' => taken' <= taken]_vars

(* A waiting request that fits is served, or something takes the room. *)
Progress == SomeoneFits ~> ~SomeoneFits
=============================================================================
