-------------------------------- MODULE Gap --------------------------------
(***************************************************************************)
(* The loop of clampBeforeGap in internal/dateTime.ts.  It halves the      *)
(* instants from lo to hi, to find the last one before a change of offset  *)
(* that skips the wall clock.                                              *)
(***************************************************************************)
EXTENDS Integers

CONSTANT Edges
ASSUME EdgesNat == Edges \subseteq Nat

(* The change is at instant change, from offset before to after *)
VARIABLES wall, change, before, after, lo, hi
vars == <<wall, change, before, after, lo, hi>>

Wall(t) == t + (IF t < change THEN before ELSE after)

Init ==
  /\ wall \in Edges /\ change \in Edges /\ before \in Edges /\ after \in Edges
  /\ change + before <= wall /\ wall < change + after
  /\ lo = wall - after /\ hi = wall - before

Next ==
  /\ lo + 1 < hi
  /\ LET mid == lo + ((hi - lo) \div 2) IN
     IF Wall(mid) <= wall THEN lo' = mid /\ hi' = hi ELSE lo' = lo /\ hi' = mid
  /\ UNCHANGED <<wall, change, before, after>>

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

(* It ends with the last instant before the change, which is the last one not after the wall clock *)
EndsBeforeChange == ~(lo + 1 < hi) => lo = change - 1
AlwaysAround == lo < change /\ change <= hi
GetsShorter == [][hi' - lo' < hi - lo /\ hi' - lo' > 0]_vars
Ends == <>[](lo = change - 1)
=============================================================================
