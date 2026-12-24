-------------------------------- MODULE Throttle ------------------------------
(***************************************************************************)
(* The token bucket of Stream.throttle.  It gets Units tokens in each      *)
(* Duration, holds at most Units + Burst, and an element takes its cost.   *)
(* "enforce" drops an element that costs more than the bucket holds, and   *)
(* "shape" delays it.  A credit counts tokens times Duration, which keeps  *)
(* every number an integer.                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Units, Burst, Duration

ASSUME Constants ==
  Units \in Nat \ {0} /\ Burst \in Nat /\ Duration \in Nat \ {0}

Max == Units + Burst

VARIABLES
  strategy,
  last,       (* when the last element that wasn't dropped arrived         *)
  credit,     (* the credit behind that element                            *)
  total,      (* the cost of all elements emitted                          *)
  log,        (* for each of them, its time and the total in front of it   *)
  dropped     (* the time and the cost of the others                       *)

vars == <<strategy, last, credit, total, log, dropped>>

Init ==
  /\ strategy = "none"
  /\ last = 0
  /\ credit = Units * Duration
  /\ total = 0
  /\ log = <<>>
  /\ dropped = <<>>

Start ==
  /\ strategy = "none"
  /\ strategy' \in {"enforce", "shape"}
  /\ UNCHANGED <<last, credit, total, log, dropped>>

Available(t) ==
  IF credit + Units * (t - last) > Max * Duration
  THEN Max * Duration
  ELSE credit + Units * (t - last)

Emit(t, c, at) ==
  /\ last' = t
  /\ credit' = Available(t) - c * Duration
  /\ total' = total + c
  /\ log' = Append(log, <<at, total>>)
  /\ UNCHANGED <<strategy, dropped>>

(* An element of cost c arrives at t.  It is dropped only if the bucket    *)
(* can't pay for it.                                                       *)
Enforce(t, c) ==
  /\ strategy = "enforce"
  /\ IF c * Duration <= Available(t)
     THEN Emit(t, c, t)
     ELSE dropped' = Append(dropped, <<t, c>>) /\ UNCHANGED <<strategy, last, credit, total, log>>

(* It waits for the moment at which the bucket can pay for it.  One that   *)
(* costs more than a full bucket can't keep any limit.                     *)
Shape(t, c) ==
  /\ strategy = "shape"
  /\ c <= Max
  /\ \E wait \in 0..(c * Duration) :
       /\ LET rest == Available(t) - c * Duration IN
            IF rest >= 0
            THEN wait = 0
            ELSE rest + Units * wait = 0
       /\ Emit(t, c, t + wait)

(* The next element arrives behind the emission of the one before.         *)
Ready(t) == \A i \in 1..Len(log) : log[i][1] <= t

Arrive(t, c) == t >= last /\ Ready(t) /\ (Enforce(t, c) \/ Shape(t, c))

CONSTANTS Horizon, MaxCost

Next == Start \/ \E t \in 0..Horizon, c \in 0..MaxCost : Arrive(t, c)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ strategy \in {"none", "enforce", "shape"}
  /\ last \in Nat
  /\ credit \in Int
  /\ total \in Nat
  /\ log \in Seq(Nat \X Nat)
  /\ dropped \in Seq(Nat \X Nat)

Budget == \A i \in 1..Len(log) :
  (total - log[i][2]) * Duration + credit <= Max * Duration + Units * (last - log[i][1])

(* When the last element was emitted, the bucket had paid for it.          *)
Paid == \A i \in 1..Len(log) :
  i = Len(log) => /\ log[i][1] >= last
                  /\ credit + Units * (log[i][1] - last) >= 0

Totals == \A i \in 1..Len(log) : log[i][2] <= total

Inv == TypeOK /\ Budget /\ Paid /\ Totals

(* From any emission to the last one, the cost is at most a full bucket    *)
(* and what flows into it in that time.                                    *)
Bandwidth == \A i \in 1..Len(log) :
  (total - log[i][2]) * Duration <= Max * Duration + Units * (log[Len(log)][1] - log[i][1])

Bound == Len(log) + Len(dropped) < 4
===============================================================================
