----------------------------- MODULE ShardLease -----------------------------
(***************************************************************************)
(* The lock of one shard as effect/cluster/Sharding uses the row leases of *)
(* SqlRunnerStorage. A runner takes the row, uses at most Setup to read    *)
(* the answer and to reset the claims of the shard, and then runs its      *)
(* entities and singletons. A refresh starts at most Interval after the    *)
(* previous one, reaches the database at any moment, and has to be         *)
(* answered within Interval, or the runner stops what it runs. A runner    *)
(* may crash or lose any message. Only the clock of the database decides   *)
(* about expiry; the runner measures durations.                            *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Runners, Nobody, Interval, Setup, Expiration

ASSUME Types ==
  /\ Nobody \notin Runners
  /\ Interval \in Nat
  /\ Setup \in Nat
  /\ Expiration \in Nat

VARIABLES now, owner, takenAt, phase, asked, begun

vars == <<now, owner, takenAt, phase, asked, begun>>

Init ==
  /\ now = 0
  /\ owner = Nobody
  /\ takenAt = 0
  /\ phase = [r \in Runners |-> "idle"]
  /\ asked = [r \in Runners |-> FALSE]
  /\ begun = [r \in Runners |-> 0]

(* No timeout of a runner may lie in the past. *)
Tick ==
  /\ \A r \in Runners :
       /\ phase[r] = "taking" => now < begun[r] + Setup
       /\ phase[r] = "using" => now < begun[r] + Interval
  /\ now' = now + 1
  /\ UNCHANGED <<owner, takenAt, phase, asked, begun>>

IsFree(r) == owner \in {Nobody, r} \/ now - takenAt > Expiration

Take(r) ==
  /\ phase[r] = "idle" /\ IsFree(r)
  /\ owner' = r /\ takenAt' = now
  /\ phase' = [phase EXCEPT ![r] = "taking"]
  /\ begun' = [begun EXCEPT ![r] = now]
  /\ UNCHANGED <<now, asked>>

Use(r) ==
  /\ phase[r] = "taking"
  /\ phase' = [phase EXCEPT ![r] = "using"]
  /\ asked' = [asked EXCEPT ![r] = FALSE]
  /\ begun' = [begun EXCEPT ![r] = now]
  /\ UNCHANGED <<now, owner, takenAt>>

(* The runner starts a refresh. *)
Ask(r) ==
  /\ phase[r] = "using" /\ ~asked[r]
  /\ asked' = [asked EXCEPT ![r] = TRUE]
  /\ begun' = [begun EXCEPT ![r] = now]
  /\ UNCHANGED <<now, owner, takenAt, phase>>

(* The database renews the row of its owner. *)
Renew(r) ==
  /\ phase[r] = "using" /\ asked[r] /\ owner = r
  /\ takenAt' = now
  /\ asked' = [asked EXCEPT ![r] = FALSE]
  /\ UNCHANGED <<now, owner, phase, begun>>

(* The shard is lost, assigned elsewhere, or a refresh timed out. *)
Stop(r) ==
  /\ phase[r] \in {"taking", "using"}
  /\ phase' = [phase EXCEPT ![r] = "stopped"]
  /\ UNCHANGED <<now, owner, takenAt, asked, begun>>

(* The release follows the end of the entities and singletons. *)
Release(r) ==
  /\ phase[r] = "stopped"
  /\ owner' = IF owner = r THEN Nobody ELSE owner
  /\ phase' = [phase EXCEPT ![r] = "idle"]
  /\ UNCHANGED <<now, takenAt, asked, begun>>

Crash(r) ==
  /\ phase' = [phase EXCEPT ![r] = "idle"]
  /\ UNCHANGED <<now, owner, takenAt, asked, begun>>

Next ==
  \/ Tick
  \/ \E r \in Runners :
       Take(r) \/ Use(r) \/ Ask(r) \/ Renew(r) \/ Stop(r) \/ Release(r) \/ Crash(r)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ now \in Nat
  /\ owner \in Runners \cup {Nobody}
  /\ takenAt \in 0..now
  /\ phase \in [Runners -> {"idle", "taking", "using", "stopped"}]
  /\ asked \in [Runners -> BOOLEAN]
  /\ begun \in [Runners -> 0..now]

(***************************************************************************)
(* The source has Setup = 2 * Interval, a timeout for each of acquire and  *)
(* resetShards, and Interval = Expiration / 3 or less. So it needs         *)
(* Interval <= Expiration / 4, and does not have it:                       *)
(* repros/bugs/distributed-slow-runner-shares-shard.ts                     *)
(***************************************************************************)
Enough == Setup + 2 * Interval <= Expiration

(* What a runner knows about its row. *)
Lease ==
  \A r \in Runners :
    /\ phase[r] = "taking" =>
         owner = r /\ takenAt = begun[r] /\ now <= takenAt + Setup
    /\ phase[r] = "using" =>
         /\ owner = r
         /\ now <= begun[r] + Interval
         /\ begun[r] <= takenAt + Setup + (IF asked[r] THEN Interval ELSE 0)

Inv == TypeOK /\ (Enough => Lease)

(* At most one runner runs the entities and singletons of the shard. *)
OneRunner == \A q, r \in Runners : phase[q] = "using" /\ phase[r] = "using" => q = r

Safe == Enough => OneRunner

Short == now <= 9
===============================================================================
