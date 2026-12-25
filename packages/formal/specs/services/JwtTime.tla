------------------------------- MODULE JwtTime -------------------------------
(* The time claims of a token. They count seconds, the clock counts           *)
(* milliseconds, and the check cuts the clock to whole seconds. The claims    *)
(* and the durations here are whole seconds. For others the check is less     *)
(* exact: repros/undecided/services-jwt-whole-seconds.ts.                     *)
EXTENDS Integers

CONSTANTS
  Seconds,    \* the values of the claims
  Tolerance,
  MaxAge

ASSUME Durations == Seconds \subseteq Int /\ Tolerance \in Nat /\ MaxAge \in Nat

VARIABLES
  clock,      \* milliseconds
  exp, nbf, iat,
  answer      \* of the last check

vars == <<clock, exp, nbf, iat, answer>>

now == clock \div 1000

Expired == exp <= now - Tolerance

NotYetValid == nbf > now + Tolerance

Future == iat > now + Tolerance

TooOld == now - iat - Tolerance > MaxAge

Check ==
  IF Expired THEN "expired"
  ELSE IF NotYetValid THEN "notYetValid"
  ELSE IF Future THEN "future"
  ELSE IF TooOld THEN "tooOld"
  ELSE "accepted"

Init ==
  /\ clock = 0
  /\ exp \in Seconds
  /\ nbf \in Seconds
  /\ iat \in Seconds
  /\ answer = "none"

Verify ==
  /\ answer' = Check
  /\ UNCHANGED <<clock, exp, nbf, iat>>

Tick ==
  /\ clock' \in Nat
  /\ clock' > clock
  /\ UNCHANGED <<exp, nbf, iat, answer>>

Next == Verify \/ Tick

Spec == Init /\ [][Next]_vars
-----------------------------------------------------------------------------
TypeOK ==
  /\ clock \in Nat
  /\ exp \in Int /\ nbf \in Int /\ iat \in Int

(* A token is accepted in this time and at no other, to the millisecond. *)
InWindow ==
  /\ (nbf - Tolerance) * 1000 <= clock
  /\ clock < (exp + Tolerance) * 1000
  /\ (iat - Tolerance) * 1000 <= clock
  /\ clock < (iat + MaxAge + Tolerance + 1) * 1000

Exact == Check = "accepted" <=> InWindow

(* Time doesn't make an old token valid again. *)
StaysOld == [][(Check \in {"expired", "tooOld"}) => Check' # "accepted"]_vars
-----------------------------------------------------------------------------
(* For the model checker *)
Near == 0..5500

SmallTick ==
  /\ clock' \in {clock + 500, clock + 999} \cap Near
  /\ UNCHANGED <<exp, nbf, iat, answer>>

SmallSpec == Init /\ [][Verify \/ SmallTick]_vars
=============================================================================
