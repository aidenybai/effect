----------------------------- MODULE PullProofs ------------------------------
(* The laws of Pull.tla for causes of any length. *)
EXTENDS Pull, NaturalsInduction, TLAPS

(* There is a first `Done` when there is one. *)
LEMMA FirstDoneIsDone ==
  ASSUME NEW cause \in Causes, HasDone(cause)
  PROVE /\ FirstDone(cause) \in DOMAIN cause
        /\ IsDone(cause, FirstDone(cause))
        /\ \A j \in DOMAIN cause : IsDone(cause, j) => FirstDone(cause) <= j
<1> DEFINE P(n) == n \in DOMAIN cause /\ IsDone(cause, n)
<1>1. DOMAIN cause \subseteq Nat
  BY DEF Causes
<1>2. \E n \in Nat : P(n)
  BY <1>1 DEF HasDone
<1>3. \E n \in Nat : P(n) /\ \A m \in 0 .. n - 1 : ~P(m)
  <2> HIDE DEF P
  <2> QED BY <1>2, SmallestNatural
<1>4. \E n \in DOMAIN cause : IsDone(cause, n) /\ \A j \in DOMAIN cause : IsDone(cause, j) => n <= j
  BY <1>1, <1>3
<1> QED BY <1>4 DEF FirstDone

(* The end is reported only when nothing really failed, with the value of   *)
(* one of the `Done` reasons.                                               *)
THEOREM EndIsTheEnd ==
  ASSUME NEW cause \in Causes, FilterDone(cause).kind = "end"
  PROVE /\ \A i \in DOMAIN cause : ~IsReal(cause, i)
        /\ \E i \in DOMAIN cause : IsDone(cause, i) /\ FilterDone(cause).value = cause[i].value
BY FirstDoneIsDone DEF FilterDone, End, Failure, HasReal

(* No failure is missed: it is still in what the consumer gets. *)
THEOREM NothingIsMissed ==
  ASSUME NEW cause \in Causes, NEW i \in DOMAIN cause, IsReal(cause, i)
  PROVE FilterDone(cause).kind = "failure" /\ i \in FilterDone(cause).reasons
BY DEF FilterDone, Failure, HasReal, IsReal, IsDone

(* A failure never carries a `Done`, and is empty only if the cause was. *)
THEOREM FailureHasNoDone ==
  ASSUME NEW cause \in Causes, FilterDone(cause).kind = "failure"
  PROVE /\ \A i \in FilterDone(cause).reasons : i \in DOMAIN cause /\ ~IsDone(cause, i)
        /\ FilterDone(cause).reasons = {} => DOMAIN cause = {}
BY DEF FilterDone, End, Failure, HasDone, HasReal, IsReal, IsDone

(* A cause without a `Done` stays as it is. *)
THEOREM KeepsOrdinaryCauses ==
  ASSUME NEW cause \in Causes, ~HasDone(cause)
  PROVE FilterDone(cause) = Failure(DOMAIN cause)
BY DEF FilterDone, HasDone

(* A batch is a value, a successful exit is the end, and a failure without a *)
(* `Done` stays.                                                             *)
THEOREM TakeIsPull ==
  ASSUME NEW take \in Takes
  PROVE /\ take.kind = "batch" => ToPull(take) = Value(take.value)
        /\ take.kind = "success" => ToPull(take) = End(take.value)
        /\ take.kind = "failure" /\ ~HasDone(take.cause) => ToPull(take) = Failure(DOMAIN take.cause)
<1>1. CASE take.kind = "batch"
  BY <1>1 DEF ToPull
<1>2. CASE take.kind = "success"
  <2> DEFINE cause == [i \in 1 .. 1 |-> [kind |-> "done", value |-> take.value]]
  <2>1. HasDone(cause) /\ ~HasReal(cause) /\ DOMAIN cause = {1}
    BY DEF HasDone, HasReal, IsDone, IsReal
  <2>2. FirstDone(cause) = 1
    BY <2>1 DEF FirstDone, IsDone
  <2>3. cause[1].value = take.value
    OBVIOUS
  <2> QED BY <1>2, <2>1, <2>2, <2>3 DEF ToPull, FilterDone
<1>3. CASE take.kind = "failure"
  <2>1. take.cause \in Causes
    BY <1>3 DEF Takes
  <2> QED BY <1>3, <2>1, KeepsOrdinaryCauses DEF ToPull
<1> QED BY <1>1, <1>2, <1>3
=============================================================================
