------------------------------- MODULE Cached --------------------------------
(***************************************************************************)
(* Effect.cached, cachedWithTTL and cachedInvalidateWithTTL.  Callers      *)
(* share the current run of the source.  The last caller that leaves a run *)
(* interrupts it, and waits for its end.  An invalidation detaches the     *)
(* current run: its callers keep it, and later callers start another one.  *)
(***************************************************************************)
CONSTANTS Callers, Runs, Nothing

ASSUME NothingNotRun == Nothing \notin Runs

VARIABLES run, detached, current, stored, caller, joined

vars == <<run, detached, current, stored, caller, joined>>

Init ==
  /\ run = [r \in Runs |-> "new"]
  /\ detached = {}
  /\ current = Nothing
  /\ stored = Nothing
  /\ caller = [c \in Callers |-> "new"]
  /\ joined = [c \in Callers |-> Nothing]

Waiters(r) == {c \in Callers : caller[c] = "waiting" /\ joined[c] = r}

Join(c, r) ==
  /\ caller' = [caller EXCEPT ![c] = "waiting"]
  /\ joined' = [joined EXCEPT ![c] = r]

Call(c) ==
  /\ caller[c] = "new"
  /\ \/ /\ current # Nothing
        /\ Join(c, current)
        /\ UNCHANGED <<run, detached, current, stored>>
     \/ /\ current = Nothing /\ stored # Nothing
        /\ caller' = [caller EXCEPT ![c] = "done"]
        /\ joined' = [joined EXCEPT ![c] = stored]
        /\ UNCHANGED <<run, detached, current, stored>>
     \/ /\ current = Nothing /\ stored = Nothing
        /\ \E r \in Runs :
             /\ run[r] = "new"
             /\ run' = [run EXCEPT ![r] = "running"]
             /\ current' = r
             /\ Join(c, r)
        /\ UNCHANGED <<detached, stored>>

Finish(r) ==
  /\ run[r] = "running"
  /\ run' = [run EXCEPT ![r] = "done"]
  /\ caller' = [c \in Callers |-> IF c \in Waiters(r) THEN "done" ELSE caller[c]]
  /\ IF current = r THEN current' = Nothing /\ stored' = r ELSE UNCHANGED <<current, stored>>
  /\ UNCHANGED <<detached, joined>>

Leave(c) ==
  /\ caller[c] = "waiting"
  /\ IF Waiters(joined[c]) = {c}
     THEN /\ run' = [run EXCEPT ![joined[c]] = "abandoned"]
          /\ current' = IF current = joined[c] THEN Nothing ELSE current
          /\ caller' = [caller EXCEPT ![c] = "leaving"]
     ELSE /\ caller' = [caller EXCEPT ![c] = "gone"]
          /\ UNCHANGED <<run, current>>
  /\ UNCHANGED <<detached, stored, joined>>

(* The source interrupts itself: its callers see that, and nothing is stored. *)
InterruptItself(r) ==
  /\ run[r] = "running"
  /\ run' = [run EXCEPT ![r] = "interrupted"]
  /\ caller' = [c \in Callers |-> IF c \in Waiters(r) THEN "done" ELSE caller[c]]
  /\ current' = IF current = r THEN Nothing ELSE current
  /\ UNCHANGED <<detached, stored, joined>>

EndAbandoned(r) ==
  /\ run[r] = "abandoned"
  /\ run' = [run EXCEPT ![r] = "interrupted"]
  /\ caller' = [c \in Callers |-> IF caller[c] = "leaving" /\ joined[c] = r THEN "gone" ELSE caller[c]]
  /\ UNCHANGED <<detached, current, stored, joined>>

Invalidate ==
  /\ detached' = detached \cup ({current} \ {Nothing})
  /\ current' = Nothing
  /\ stored' = Nothing
  /\ UNCHANGED <<run, caller, joined>>

Expire ==
  /\ stored' = Nothing
  /\ UNCHANGED <<run, detached, current, caller, joined>>

Next ==
  \/ \E c \in Callers : Call(c) \/ Leave(c)
  \/ \E r \in Runs : Finish(r) \/ InterruptItself(r) \/ EndAbandoned(r)
  \/ Invalidate
  \/ Expire

Spec == Init /\ [][Next]_vars /\ \A r \in Runs : WF_vars(Finish(r)) /\ WF_vars(EndAbandoned(r))

TypeOK ==
  /\ run \in [Runs -> {"new", "running", "done", "abandoned", "interrupted"}]
  /\ detached \in SUBSET Runs
  /\ current \in Runs \cup {Nothing}
  /\ stored \in Runs \cup {Nothing}
  /\ caller \in [Callers -> {"new", "waiting", "done", "leaving", "gone"}]
  /\ joined \in [Callers -> Runs \cup {Nothing}]

(* Only an invalidation lets two runs that somebody waits for overlap. *)
OneRun == \A r, s \in Runs \ detached : run[r] = "running" /\ run[s] = "running" => r = s

(* A run goes on while a caller waits for it, and is interrupted after that. *)
RunningIffAwaited == \A r \in Runs : run[r] = "running" <=> Waiters(r) # {}

(* An abandoned run is never stored. *)
StoredDone == stored # Nothing => run[stored] = "done"

CallersDone ==
  \A c \in Callers :
    caller[c] = "done" => joined[c] \in Runs /\ run[joined[c]] \in {"done", "interrupted"}

LeavingWaits ==
  \A c \in Callers : caller[c] = "leaving" => joined[c] \in Runs /\ run[joined[c]] = "abandoned"

CurrentRuns ==
  /\ current # Nothing => run[current] = "running" /\ current \notin detached
  /\ \A r \in Runs \ detached : run[r] = "running" => r = current
  /\ \A r \in detached : run[r] # "new"
  /\ \A c \in Callers : caller[c] = "waiting" => joined[c] \in Runs

Inv == TypeOK /\ OneRun /\ RunningIffAwaited /\ StoredDone /\ CallersDone /\ LeavingWaits /\ CurrentRuns

CallersReturn == \A c \in Callers : caller[c] = "waiting" ~> caller[c] \in {"done", "gone"}
=============================================================================
