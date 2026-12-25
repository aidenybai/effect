------------------------------- MODULE Sizes -------------------------------
(***************************************************************************)
(* ByteSize.ts: format, which picks a unit and rounds, and the exact       *)
(* scaling of a decimal by a unit.                                         *)
(***************************************************************************)
EXTENDS Integers, Powers

CONSTANTS Sizes, Digits, Places, Precisions, LastUnit
ASSUME ConstantsNat ==
  /\ Sizes \subseteq Nat /\ Digits \subseteq Nat /\ Places \subseteq Nat /\ Precisions \subseteq Nat
  /\ LastUnit \in Nat

VARIABLES call, answer

Bases == {1000, 1024}

(* v / f in units of 1 / s, to the nearest and up at a tie *)
Rounded(v, f, s) == (v * s * 2 + f) \div (f * 2)

(* The largest unit that isn't larger than the size.  Units are the powers of the base up to top. *)
UnitOf(v, base, top) ==
  CHOOSE i \in 0..top : Pow(base, i) <= v /\ (i = top \/ v < Pow(base, i + 1))
(* or the next one, when the rounded number would be a whole one of those *)
Format(v, base, top, s) ==
  LET i == UnitOf(v, base, top)
      r == Rounded(v, Pow(base, i), s)
  IN  IF i < top /\ r >= base * s
      THEN [unit |-> i + 1, number |-> Rounded(v, Pow(base, i + 1), s)]
      ELSE [unit |-> i, number |-> r]

(* n / 10 ** k units of f bytes *)
Scale(n, k, f) ==
  IF (n * f) % Pow(10, k) = 0 THEN [size |-> (n * f) \div Pow(10, k)] ELSE [none |-> TRUE]

-----------------------------------------------------------------------------
(* One call after another.  Sizes.tla.ts makes the same calls to the source *)

Calls ==
  [op : {"format"}, size : Sizes \ {0}, base : Bases, precision : Precisions]
    \cup [op : {"scale"}, digits : Digits, places : Places, base : Bases, unit : 0..LastUnit]

Answer(c) ==
  CASE c.op = "format" -> Format(c.size, c.base, LastUnit, Pow(10, c.precision))
    [] c.op = "scale" -> Scale(c.digits, c.places, Pow(c.base, c.unit))

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

Nearest(v, f, s, r) == 2 * (r * f - v * s) <= f /\ 2 * (v * s - r * f) < f

(* The text is the nearest number of its unit, and that is 1 or more, and less than the next unit *)
Formats(v, base, top, s, a) ==
  /\ a.unit \in 0..top
  /\ Nearest(v, Pow(base, a.unit), s, a.number)
  /\ s <= a.number
  /\ a.unit < top => a.number < base * s
FormatIsNearest ==
  call.op = "format" => Formats(call.size, call.base, LastUnit, Pow(10, call.precision), answer)

(* A size is exact, or there is none *)
Scales(n, k, f, a) ==
  \/ a = [none |-> TRUE] /\ \A m \in Nat : m * Pow(10, k) # n * f
  \/ \E m \in Nat : a = [size |-> m] /\ m * Pow(10, k) = n * f
ScaleIsExact ==
  call.op = "scale" /\ answer # [none |-> TRUE] =>
    answer.size * Pow(10, call.places) = call.digits * Pow(call.base, call.unit)
=============================================================================
