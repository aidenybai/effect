------------------------------ MODULE Callback -------------------------------
(***************************************************************************)
(* Effect.callback.  first is the value of the first resume, or Pending.   *)
(* An interrupt that comes before any resume runs the cleanup that         *)
(* register returned, and the fiber ends after that cleanup.  If           *)
(* register resumes before it returns, no cleanup exists.                  *)
(***************************************************************************)
CONSTANTS Values, Pending

ASSUME PendingNotValue == Pending \notin Values

VARIABLES phase, first, cleanup

vars == <<phase, first, cleanup>>

Init == phase = "registering" /\ first = Pending /\ cleanup = "none"

(* register returns, after it resumed or not. *)
Register ==
  /\ phase = "registering"
  /\ \/ phase' = "waiting" /\ UNCHANGED first
     \/ phase' = "resumed" /\ first' \in Values
  /\ UNCHANGED cleanup

Resume(value) ==
  /\ phase = "waiting"
  /\ phase' = "resumed"
  /\ first' = value
  /\ UNCHANGED cleanup

Interrupt ==
  /\ phase = "waiting"
  /\ phase' = "interrupted"
  /\ cleanup' = "running"
  /\ UNCHANGED first

EndCleanup ==
  /\ cleanup = "running"
  /\ cleanup' = "done"
  /\ UNCHANGED <<phase, first>>

(* Every later resume does nothing: it is a stuttering step. *)
Next == Register \/ (\E value \in Values : Resume(value)) \/ Interrupt \/ EndCleanup

Spec == Init /\ [][Next]_vars /\ WF_vars(EndCleanup)

TypeOK ==
  /\ phase \in {"registering", "waiting", "resumed", "interrupted"}
  /\ first \in Values \cup {Pending}
  /\ cleanup \in {"none", "running", "done"}

CleanupOnlyOnInterrupt == cleanup # "none" <=> phase = "interrupted"

OneOutcome == first # Pending <=> phase = "resumed"

Inv == TypeOK /\ CleanupOnlyOnInterrupt /\ OneOutcome

FirstResumeWins == [][first # Pending => first' = first]_vars

CleansUp == phase = "interrupted" ~> cleanup = "done"
=============================================================================
