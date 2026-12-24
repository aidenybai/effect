-------------------------------- MODULE Race ---------------------------------
(***************************************************************************)
(* Effect.raceAll and Effect.raceAllFirst.  firstWins says that any exit   *)
(* decides the race, and not only a success.  winner is the racer that     *)
(* decided it, or Nobody.  An interrupt of the race that comes first       *)
(* leaves it without a winner.  asked is the set of racers that an         *)
(* interrupt has reached.  One step can end several racers and return the  *)
(* result.                                                                 *)
(***************************************************************************)
CONSTANTS Racers, Nobody

ASSUME NobodyNotRacer == Nobody \notin Racers

VARIABLES firstWins, outcome, winner, asked, cancelled, result

vars == <<firstWins, outcome, winner, asked, cancelled, result>>

Endings == {"success", "failure", "interrupted"}

Init ==
  /\ firstWins \in BOOLEAN
  /\ outcome = [r \in Racers |-> "running"]
  /\ winner = Nobody
  /\ asked = {}
  /\ cancelled = FALSE
  /\ result = "none"

Decides(r, outcomes) ==
  /\ outcome[r] = "running"
  /\ outcomes[r] = "success" \/ (firstWins /\ outcomes[r] \in Endings)

Running(outcomes) == {r \in Racers : outcomes[r] = "running"}

(* An interrupt of the race that comes after the winner may come too late. *)
Expected(outcomes, who, isCancelled) ==
  (IF isCancelled THEN {"interrupted"} ELSE {})
    \cup (IF who # Nobody THEN {outcomes[who]} ELSE {})
    \cup (IF ~isCancelled /\ who = Nobody THEN {"failure"} ELSE {})

Advance(outcomes, interrupted, cancels) ==
  /\ result = "none"
  /\ \A r \in Racers : outcome[r] = "running" \/ outcomes[r] = outcome[r]
  /\ interrupted \in SUBSET Racers
  /\ outcome' = outcomes
  /\ cancelled' = (cancelled \/ cancels)
  /\ winner' \in Racers \cup {Nobody}
  /\ IF winner # Nobody \/ cancelled \/ \A r \in Racers : ~Decides(r, outcomes)
     THEN winner' = winner
     ELSE winner' # Nobody /\ Decides(winner', outcomes)
  /\ asked' = asked \cup interrupted
  /\ winner' # Nobody \/ cancelled' => Running(outcomes) \subseteq asked'
  /\ IF Running(outcomes) = {}
     THEN result' \in Expected(outcomes, winner', cancelled')
     ELSE result' = "none"
  /\ firstWins' = firstWins

Next ==
  \E outcomes \in [Racers -> {"running"} \cup Endings], interrupted \in SUBSET Racers, cancels \in BOOLEAN :
    Advance(outcomes, interrupted, cancels)

End(r) ==
  /\ outcome[r] = "running"
  /\ \E ending \in Endings, interrupted \in SUBSET Racers :
       Advance([outcome EXCEPT ![r] = ending], interrupted, FALSE)

Spec == Init /\ [][Next]_vars /\ \A r \in Racers : WF_vars(End(r))

TypeOK ==
  /\ firstWins \in BOOLEAN
  /\ outcome \in [Racers -> {"running"} \cup Endings]
  /\ winner \in Racers \cup {Nobody}
  /\ asked \in SUBSET Racers
  /\ cancelled \in BOOLEAN
  /\ result \in {"none"} \cup Endings

(* The race returns after its last racer. *)
WaitsForLosers == result # "none" => Running(outcome) = {}

(* A decided race has interrupted every racer that still runs. *)
LosersAsked == winner # Nobody \/ cancelled => Running(outcome) \subseteq asked

WinnerCounts ==
  winner # Nobody =>
    /\ outcome[winner] \in Endings
    /\ firstWins \/ outcome[winner] = "success"
    /\ cancelled \/ result \in {"none", outcome[winner]}

NobodyWon ==
  winner = Nobody /\ ~cancelled =>
    \A r \in Racers : outcome[r] # "success" /\ (firstWins => outcome[r] = "running")

Inv == TypeOK /\ WaitsForLosers /\ LosersAsked /\ WinnerCounts /\ NobodyWon

(* Effect.raceAll fails only once every racer has failed. *)
FailsLast ==
  result = "failure" /\ ~firstWins /\ ~cancelled =>
    \A r \in Racers : outcome[r] \in {"failure", "interrupted"}

DecidesOnce == [][winner # Nobody => winner' = winner]_vars

Finishes == <>(result # "none")
=============================================================================
