------------------------ MODULE PartitionedSemaphore ------------------------
(***************************************************************************)
(* effect/PartitionedSemaphore for requests of any size from any groups.   *)
(* A request that waits keeps the permits it got so far. That can end in a *)
(* deadlock, unless at most one of them has some.                          *)
(*                                                                         *)
(*   free       permits that nobody has                                    *)
(*   need[r]    the permits that request r asks for                        *)
(*   group[r]   the group (the partition key) that r belongs to            *)
(*   got[r]     the permits that r has                                     *)
(*   waiting    requests that wait for the rest of their permits           *)
(*   holding    requests that got everything and didn't release it yet     *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Permits, Groups, MaxRequests

ASSUME ConstantTypes == Permits \in Nat /\ MaxRequests \in Nat

VARIABLES free, need, group, got, waiting, holding

vars == <<free, need, group, got, waiting, holding>>

Requests == DOMAIN need

Units(f) == {u \in (DOMAIN f) \X (1..Permits) : u[2] <= f[u[1]]}

(* What the requests in S still miss when they have g. *)
Missing(S, g) == {u \in S \X (1..Permits) : g[u[1]] < u[2] /\ u[2] <= need[u[1]]}

Init ==
  /\ free = Permits
  /\ need = <<>> /\ group = <<>> /\ got = <<>>
  /\ waiting = {} /\ holding = {}

Take(r, n, k) ==
  /\ r \notin Requests
  /\ need' = [q \in Requests \cup {r} |-> IF q = r THEN n ELSE need[q]]
  /\ group' = [q \in Requests \cup {r} |-> IF q = r THEN k ELSE group[q]]
  /\ IF n <= free
     THEN /\ free' = free - n
          /\ got' = [q \in Requests \cup {r} |-> IF q = r THEN n ELSE got[q]]
          /\ holding' = holding \cup {r} /\ waiting' = waiting
     ELSE /\ free' = 0
          /\ got' = [q \in Requests \cup {r} |-> IF q = r THEN free ELSE got[q]]
          /\ holding' = holding /\ waiting' = waiting \cup {r}

(***************************************************************************)
(* The requests in W wait and the ones in H hold permits, all have g, and  *)
(* `pool` permits are free. The requests in S get all that they miss, and  *)
(* then p gets the rest. A request that has some permits already is first. *)
(* Which group comes next is left open, since the turns aren't fair:       *)
(* repros/bugs/concurrency-partitioned-semaphore-starvation.ts.            *)
(***************************************************************************)
Share(W, H, g, pool) ==
  \E S \in SUBSET W :
    LET rest == pool - Cardinality(Missing(S, g)) IN
    /\ rest >= 0
    /\ S # {} => \A q \in W \ S : g[q] = 0
    /\ \A s \in S, q \in W \ S : group[q] = group[s] => s < q
    /\ waiting' = W \ S
    /\ holding' = H \cup S
    /\ \/ /\ S = W
          /\ free' = rest
          /\ got' = [q \in Requests |-> IF q \in S THEN need[q] ELSE g[q]]
       \/ \E p \in W \ S :
            /\ \A q \in W \ S : group[q] = group[p] => p <= q
            /\ \A q \in W \ S : g[q] > 0 => q = p
            /\ rest < need[p] - g[p]
            /\ free' = 0
            /\ got' = [q \in Requests |->
                 IF q \in S THEN need[q] ELSE IF q = p THEN g[p] + rest ELSE g[q]]

(* A holder releases its permits, or a waiting request is interrupted. *)
GiveBack(r) ==
  /\ UNCHANGED <<need, group>>
  /\ Share(waiting \ {r}, holding \ {r}, [got EXCEPT ![r] = 0], free + got[r])

Next ==
  \/ \E n \in 1..Permits, k \in Groups :
       /\ Cardinality(Requests) < MaxRequests
       /\ Take(Cardinality(Requests) + 1, n, k)
  \/ \E r \in waiting \cup holding : GiveBack(r)

Spec == Init /\ [][Next]_vars

FairSpec == Spec /\ WF_vars(\E r \in holding : GiveBack(r))

-----------------------------------------------------------------------------

TypeOK ==
  /\ free \in Nat
  /\ IsFiniteSet(Requests) /\ Requests \subseteq Nat
  /\ need \in [Requests -> 1..Permits]
  /\ got \in [Requests -> 0..Permits]
  /\ DOMAIN group = Requests
  /\ waiting \subseteq Requests /\ holding \subseteq Requests
  /\ waiting \cap holding = {}

(* No permit is lost, and none is made up. *)
Conserved == free + Cardinality(Units(got)) = Permits

HoldersHaveAll ==
  /\ \A r \in holding : got[r] = need[r]
  /\ \A r \in waiting : got[r] < need[r]
  /\ \A r \in Requests \ (waiting \cup holding) : got[r] = 0

NobodyWaitsBesidePermits == waiting # {} => free = 0

OnlyOneHasSome == \A q, r \in waiting : got[q] > 0 /\ got[r] > 0 => q = r

Inv == TypeOK /\ Conserved /\ HoldersHaveAll /\ NobodyWaitsBesidePermits /\ OnlyOneHasSome

(* The waiting requests never wait only for each other. *)
NoDeadlock == waiting # {} => holding # {}

(* When every holder releases in the end, every request is served. *)
Progress == waiting # {} ~> waiting = {}
=============================================================================
