--------------------------------- MODULE Timed --------------------------------
(***************************************************************************)
(* Stream.debounce and Stream.groupedWithin, whose emissions depend on     *)
(* when the elements arrive.  Element x is the x-th arrival.  What reaches *)
(* the consumer is a range of elements: one element from debounce, and a   *)
(* group from groupedWithin.                                               *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
  Duration,
  Size        (* the size of a full group                                  *)

ASSUME Constants == Duration \in Nat \ {0} /\ Size \in Nat \ {0, 1}

VARIABLES
  kind,
  times,      (* when each element arrived                                 *)
  log,        (* the emissions: the time, the first and the last element   *)
  done

vars == <<kind, times, log, done>>

n == Len(times)

Seen == IF log = <<>> THEN 0 ELSE log[Len(log)][3]

Pending == Seen < n

(* A new element restarts the pause of debounce.  The time of a group      *)
(* starts with its first element.                                          *)
Deadline == times[IF kind = "debounce" THEN n ELSE Seen + 1] + Duration

First == IF kind = "debounce" THEN n ELSE Seen + 1

IsNow(t) ==
  /\ \A i \in 1..n : times[i] <= t
  /\ \A i \in 1..Len(log) : log[i][1] <= t

Init == kind = "none" /\ times = <<>> /\ log = <<>> /\ done = FALSE

Start ==
  /\ kind = "none"
  /\ kind' \in {"debounce", "groupedWithin"}
  /\ UNCHANGED <<times, log, done>>

Arrive(t) ==
  /\ kind /= "none"
  /\ ~done
  /\ IsNow(t)
  /\ Pending => t < Deadline
  /\ times' = Append(times, t)
  /\ log' = IF kind = "groupedWithin" /\ n + 1 - Seen = Size
            THEN Append(log, <<t, Seen + 1, n + 1>>)
            ELSE log
  /\ UNCHANGED <<kind, done>>

Fire ==
  /\ kind /= "none"
  /\ ~done
  /\ Pending
  /\ log' = Append(log, <<Deadline, First, n>>)
  /\ UNCHANGED <<kind, times, done>>

(* The end of the source doesn't wait.                                     *)
End(t) ==
  /\ kind /= "none"
  /\ ~done
  /\ IsNow(t)
  /\ Pending => t < Deadline
  /\ log' = IF Pending THEN Append(log, <<t, First, n>>) ELSE log
  /\ done' = TRUE
  /\ UNCHANGED <<kind, times>>

CONSTANT Horizon

Next == Start \/ Fire \/ \E t \in 0..Horizon : Arrive(t) \/ End(t)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ kind \in {"none", "debounce", "groupedWithin"}
  /\ times \in Seq(Nat)
  /\ log \in Seq(Nat \X Nat \X Nat)
  /\ done \in BOOLEAN

Sorted == \A i, j \in 1..n : i <= j => times[i] <= times[j]

Ranges == \A i \in 1..Len(log) :
  /\ 1 <= log[i][2] /\ log[i][2] <= log[i][3] /\ log[i][3] <= n

(* The emissions keep the order, and no element is in two of them.         *)
Ordered == \A i, j \in 1..Len(log) : i < j => log[i][3] < log[j][2]

(* groupedWithin loses nothing: a group starts where the one before ends.  *)
Contiguous == kind = "groupedWithin" =>
  /\ \A i \in 1..Len(log) : log[i][2] = 1 \/ \E j \in 1..(i - 1) : log[j][3] + 1 = log[i][2]
  /\ \A i \in 1..Len(log) : log[i][3] - log[i][2] < Size

(* It holds no element back for longer than Duration, and emits a smaller  *)
(* group only when that time is over or the source has ended.              *)
InTime == kind = "groupedWithin" =>
  /\ \A i \in 1..Len(log) : \A x \in log[i][2]..log[i][3] : log[i][1] <= times[x] + Duration
  /\ Pending => n - Seen < Size
  /\ \A i \in 1..Len(log) :
       \/ log[i][3] - log[i][2] = Size - 1
       \/ log[i][1] = times[log[i][2]] + Duration
       \/ done /\ i = Len(log)

(* debounce emits an element only behind a pause, or at the end.  It drops *)
(* one only if another arrives in its pause.                               *)
Paused == kind = "debounce" =>
  /\ \A i \in 1..Len(log) :
       /\ log[i][2] = log[i][3]
       /\ \/ log[i][1] = times[log[i][2]] + Duration
          \/ done /\ i = Len(log)
       /\ log[i][3] < n => times[log[i][3] + 1] >= log[i][1]
  /\ \A x \in 1..n : \/ \E i \in 1..Len(log) : log[i][2] = x
                     \/ x = n /\ ~done
                     \/ x < n /\ times[x + 1] < times[x] + Duration

NoneIsNothing == kind = "none" => times = <<>> /\ log = <<>> /\ ~done

Early == Pending => times[n] <= Deadline

NothingLeft == done => ~Pending

Inv ==
  /\ TypeOK
  /\ Sorted
  /\ Ranges
  /\ Ordered
  /\ Contiguous
  /\ InTime
  /\ Paused
  /\ NoneIsNothing
  /\ Early
  /\ NothingLeft

Bound == n < 4
===============================================================================
