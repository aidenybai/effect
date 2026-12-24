---------------------------------- MODULE Share --------------------------------
(***************************************************************************)
(* Stream.share.  The first consumer starts the upstream, later ones join  *)
(* it, and the last one to leave closes it.  A consumer sees one stretch   *)
(* of one run of the upstream, with no gap in it.                          *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Consumers, Size, MostRuns

VARIABLES
  status,
  out,   (* the elements each consumer saw, with the run they are from     *)
  runs,  (* how often the upstream was started                             *)
  open,  (* the runs that hold their resource                              *)
  over   (* whether the last run came to its end                           *)

vars == <<status, out, runs, open, over>>

Statuses == {"idle", "running", "succeeded", "interrupted"}

Init ==
  /\ status = [c \in Consumers |-> "idle"]
  /\ out = [c \in Consumers |-> <<>>]
  /\ runs = 0
  /\ open = {}
  /\ over = FALSE

Start(c) ==
  /\ status[c] = "idle"
  /\ status' = [status EXCEPT ![c] = "running"]
  /\ UNCHANGED <<out, runs, open, over>>

(* What a consumer has seen after at most one element more.                *)
More(seen) ==
  {seen} \cup
  {Append(seen, one) : one \in
    {e \in (1..runs) \X (1..Size) :
      seen # <<>> => e = <<seen[Len(seen)][1], seen[Len(seen)][2] + 1>>}}

IsWhole(seen) == seen # <<>> => seen[Len(seen)][2] = Size

MayBe(c, after) ==
  \/ after = status[c]
  \/ /\ status[c] = "running"
     /\ after = "interrupted" \/ (after = "succeeded" /\ IsWhole(out'[c]))

(* One task can serve every consumer.  The last one to leave waits for the *)
(* upstream to close, and only a consumer lets the upstream start.         *)
Work ==
  /\ out' \in {next \in [Consumers -> UNION {More(out[c]) : c \in Consumers}] :
       \A c \in Consumers :
         next[c] = out[c] \/ (status[c] = "running" /\ next[c] \in More(out[c]))}
  /\ status' \in {next \in [Consumers -> Statuses] : \A c \in Consumers : MayBe(c, next[c])}
  /\ \/ UNCHANGED <<runs, open>> /\ over' \in {over, TRUE}
     \/ /\ UNCHANGED runs
        /\ open' = {}
        /\ over' \in {over, TRUE}
        /\ over' \/ \A c \in Consumers : status'[c] # "running"
     \/ /\ open = {}
        /\ runs < MostRuns
        /\ runs' = runs + 1
        /\ open' = {runs + 1}
        /\ over' = FALSE
  /\ (\A c \in Consumers : status'[c] # "running") => open' = {}

Next == Work \/ \E c \in Consumers : Start(c)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ status \in [Consumers -> Statuses]
  /\ out \in [Consumers -> Seq(Nat \X Nat)]
  /\ runs \in Nat
  /\ open \in SUBSET (1..runs)
  /\ over \in BOOLEAN

OneOpen == \A a, b \in open : a = b

(* The upstream is closed when no consumer is left.                        *)
Released == (\A c \in Consumers : status[c] # "running") => open = {}

NoGap ==
  \A c \in Consumers : \A i \in 1..(Len(out[c]) - 1) :
    out[c][i + 1] = <<out[c][i][1], out[c][i][2] + 1>>

ToTheEnd == \A c \in Consumers : status[c] = "succeeded" => IsWhole(out[c])

(* The upstream isn't closed early while a consumer is there.              *)
Kept ==
  [][open # {} /\ open' = {} => over' \/ \A c \in Consumers : status'[c] # "running"]_vars
===============================================================================
