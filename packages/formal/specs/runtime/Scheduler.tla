------------------------------ MODULE Scheduler ------------------------------
(***************************************************************************)
(* The dispatcher of MixedScheduler.  A task that is scheduled joins the   *)
(* round that runs next.  A round runs by priority, then in the order of   *)
(* scheduling, and tasks that it schedules wait for a later round.  stamp  *)
(* is the order of scheduling and place the order of running, 0 for never. *)
(***************************************************************************)
EXTENDS Naturals

(* Numbers is Nat, or as much of it as TLC needs. *)
CONSTANTS Tasks, Priorities, Numbers

ASSUME AreNumbers == Priorities \subseteq Nat /\ Numbers \subseteq Nat

VARIABLES priority, stamp, round, place, next, turn, isArmed

vars == <<priority, stamp, round, place, next, turn, isArmed>>

Init ==
  /\ priority \in [Tasks -> Priorities]
  /\ stamp = [t \in Tasks |-> 0]
  /\ round = [t \in Tasks |-> 0]
  /\ place = [t \in Tasks |-> 0]
  /\ next = 0
  /\ turn = 1
  /\ isArmed = FALSE

Before(t, u) ==
  \/ round[t] < round[u]
  \/ /\ round[t] = round[u]
     /\ priority[t] < priority[u] \/ (priority[t] = priority[u] /\ stamp[t] < stamp[u])

Schedule(t) ==
  /\ stamp[t] = 0
  /\ next' = next + 1
  /\ stamp' = [stamp EXCEPT ![t] = next']
  /\ round' = [round EXCEPT ![t] = turn]
  /\ isArmed' = TRUE
  /\ UNCHANGED <<priority, place, turn>>

(* Runs one round, or with flush every round until nothing is left. *)
Run ==
  /\ isArmed
  /\ UNCHANGED priority
  /\ turn' \in Numbers /\ turn' > turn
  /\ next' \in Numbers /\ next' >= next
  /\ stamp' \in [Tasks -> Numbers]
  /\ \A t \in Tasks :
       IF stamp[t] # 0 THEN stamp'[t] = stamp[t]
       ELSE stamp'[t] # 0 => stamp'[t] > next /\ stamp'[t] <= next'
  /\ \A t, u \in Tasks : stamp[t] = 0 /\ stamp'[t] # 0 /\ stamp'[t] = stamp'[u] => t = u
  /\ round' \in [Tasks -> Numbers]
  /\ \A t \in Tasks :
       IF stamp[t] = 0 /\ stamp'[t] # 0 THEN round'[t] > turn /\ round'[t] <= turn'
       ELSE round'[t] = round[t]
  /\ place' \in [Tasks -> Numbers]
  /\ \A t \in Tasks :
       /\ place[t] # 0 => place'[t] = place[t]
       /\ place'[t] # 0 <=> stamp'[t] # 0 /\ round'[t] < turn'
  /\ \A t, u \in Tasks :
       /\ place[t] # 0 /\ place[u] = 0 /\ place'[u] # 0 => place'[t] < place'[u]
       /\ place[t] = 0 /\ place[u] = 0 /\ place'[t] # 0 /\ place'[u] # 0 /\ Before(t, u)' =>
            place'[t] < place'[u]
  /\ isArmed' = (\E t \in Tasks : stamp'[t] # 0 /\ place'[t] = 0)

Next == Run \/ \E t \in Tasks : Schedule(t)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ priority \in [Tasks -> Priorities]
  /\ stamp \in [Tasks -> Nat]
  /\ round \in [Tasks -> Nat]
  /\ place \in [Tasks -> Nat]
  /\ next \in Nat
  /\ turn \in Nat
  /\ isArmed \in BOOLEAN

(* A task that waits always has a callback of setImmediate to run it. *)
NeverForgotten == isArmed <=> \E t \in Tasks : stamp[t] # 0 /\ place[t] = 0

Bounds ==
  \A t \in Tasks :
    /\ stamp[t] <= next
    /\ stamp[t] # 0 => round[t] <= turn
    /\ place[t] # 0 <=> stamp[t] # 0 /\ round[t] < turn

StampsDiffer == \A t, u \in Tasks : stamp[t] # 0 /\ stamp[t] = stamp[u] => t = u

(* Tasks run by round, then by priority, then first in first out. *)
RunsInOrder ==
  \A t, u \in Tasks : place[t] # 0 /\ place[u] # 0 /\ Before(t, u) => place[t] < place[u]

Inv == TypeOK /\ NeverForgotten /\ Bounds /\ StampsDiffer /\ RunsInOrder

(* A task runs once: its place never changes. *)
RunsOnce == [][\A t \in Tasks : place[t] # 0 => place'[t] = place[t]]_vars
=============================================================================
