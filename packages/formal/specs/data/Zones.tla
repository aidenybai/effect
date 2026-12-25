------------------------------- MODULE Zones -------------------------------
(***************************************************************************)
(* internal/dateTime.ts: from a wall clock to an instant and back, in a    *)
(* time zone that changes its offset once within a day of the time.        *)
(*                                                                         *)
(* Instants and offsets are milliseconds, and instant 0 is the change of   *)
(* the offset.  A wall clock is an instant plus its offset.                *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Offsets, Deltas, Phases
Day == 86400000
ASSUME ConstantsNat ==
  /\ Offsets \subseteq 0..(Day - 1) /\ Deltas \subseteq Nat /\ Phases \subseteq 0..(Day - 1)

VARIABLES call, answer

IsZone(z) ==
  /\ z.before \in Int /\ z.after \in Int /\ z.before # z.after
  /\ -Day < z.before /\ z.before < Day /\ -Day < z.after /\ z.after < Day

Offset(z, t) == IF t < 0 THEN z.before ELSE z.after
Wall(z, t) == t + Offset(z, t)

At(t) == [instant |-> t]
Rejected == [none |-> TRUE]

-----------------------------------------------------------------------------
(* clampBeforeGap ends with the last instant before the change.  Gap.tla has its loop. *)
BeforeGap == -1

(* makeZonedFromAdjusted *)
Resolve(z, w, choice) ==
  LET b == Offset(z, w - Day)
      a == Offset(z, w + Day)
  IN  IF b = a THEN At(w - b)
      ELSE IF b < a THEN
        IF Offset(z, w - a) = a THEN At(w - a)
        ELSE IF w # Wall(z, w - b) THEN
          CASE choice = "reject" -> Rejected
            [] choice = "earlier" -> At(w - a)
            [] choice = "endOf" -> At(BeforeGap)
            [] choice \in {"compatible", "later"} -> At(w - b)
        ELSE At(w - b)
      ELSE IF Offset(z, w - b) = b THEN
        IF choice \in {"earlier", "compatible"} THEN At(w - b)
        ELSE IF Offset(z, (w - b) + (b - a)) = b THEN At(w - b)
        ELSE IF choice = "reject" THEN Rejected ELSE At(w - a)
      ELSE At(w - a)

(* mutateWithOffset, for units shorter than a day: the wall clock w, near the instant t *)
ResolveNear(z, t, w, choice) ==
  LET near == w - Offset(z, t) IN
  IF Offset(z, near) = Offset(z, t) THEN At(near) ELSE Resolve(z, w, choice)

(* startOfDate and endOfDate for units of one length.  phase is the time of day of the change, in UTC. *)
Start(w, phase, size) == w - ((w + phase) % size)
End(w, phase, size) == Start(w, phase, size) + size - 1
Nearest(w, phase, size) ==
  LET start == Start(w, phase, size) IN
  IF w - start < (start + size) - w THEN start ELSE start + size

(* mutateRounding *)
Round(z, t, w, size, choice) == IF size >= Day THEN Resolve(z, w, choice) ELSE ResolveNear(z, t, w, choice)

StartOf(z, t, phase, size) == Round(z, t, Start(Wall(z, t), phase, size), size, "compatible")
EndOf(z, t, phase, size) == Round(z, t, End(Wall(z, t), phase, size), size, "endOf")
NearestOf(z, t, phase, size) == Round(z, t, Nearest(Wall(z, t), phase, size), size, "compatible")

-----------------------------------------------------------------------------
(* One call after another.  Zones.tla.ts makes some of the same calls to the source, in zones that *)
(* exist, for walls that are near the two ends of the change                                        *)

Signed(S) == S \cup {-n : n \in S}
ZoneSet == {z \in [before : Signed(Offsets), after : Signed(Offsets)] : z.before # z.after}
Choices == {"earlier", "later", "compatible", "reject"}
Sizes == {1000, 60000, 3600000, Day}

Calls ==
  [op : {"wall"}, zone : ZoneSet, at : Signed(Deltas)]
    \cup [op : {"resolve"}, zone : ZoneSet, end : {"before", "after"}, delta : Signed(Deltas), choice : Choices]
    \cup [op : {"startOf", "endOf", "nearest"}, zone : ZoneSet, at : Signed(Deltas), phase : Phases, size : Sizes]

WallOf(c) == c.delta + (IF c.end = "before" THEN c.zone.before ELSE c.zone.after)

Answer(c) ==
  CASE c.op = "wall" -> [wall |-> Wall(c.zone, c.at)]
    [] c.op = "resolve" -> Resolve(c.zone, WallOf(c), c.choice)
    [] c.op = "startOf" -> StartOf(c.zone, c.at, c.phase, c.size)
    [] c.op = "endOf" -> EndOf(c.zone, c.at, c.phase, c.size)
    [] c.op = "nearest" -> NearestOf(c.zone, c.at, c.phase, c.size)

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

-----------------------------------------------------------------------------
(* What the docs of Disambiguation promise *)

(* No instant has this wall clock, or two do *)
Skipped(z, w) == z.before <= w /\ w < z.after
Repeated(z, w) == z.after <= w /\ w < z.before
Instants(z, w) == {t \in {w - z.before, w - z.after} : Wall(z, t) = w}

Resolves(z, w, choice, a) ==
  IF Skipped(z, w) THEN
    CASE choice = "reject" -> a = Rejected
      [] choice = "earlier" -> a = At(w - z.after) /\ a.instant < 0
      [] choice \in {"compatible", "later"} -> a = At(w - z.before) /\ a.instant >= 0
      [] choice = "endOf" -> a = At(-1)
  ELSE IF Repeated(z, w) /\ choice = "reject" THEN a = Rejected
  ELSE /\ a = At(a.instant) /\ a.instant \in Instants(z, w)
       /\ choice \in {"earlier", "compatible"} => \A t \in Instants(z, w) : a.instant <= t
       /\ choice \in {"later", "endOf"} => \A t \in Instants(z, w) : a.instant >= t
ResolveIsRight ==
  call.op = "resolve" => Resolves(call.zone, WallOf(call), call.choice, answer)

(* The start has the wall clock of the start of the unit, and isn't after the time.  If the change *)
(* skips it, the start is after the change (repros/bugs/data-datetime-startof-gap.ts).              *)
Starts(z, t, phase, size, a) ==
  LET start == Start(Wall(z, t), phase, size) IN
  /\ (start + phase) % size = 0
  /\ ~Skipped(z, start) => a.instant <= t /\ Wall(z, a.instant) = start
  /\ Skipped(z, start) => a.instant >= 0
StartOfIsRight ==
  call.op = "startOf" => Starts(call.zone, call.at, call.phase, call.size, answer)

(* The end isn't before the time, and is the last instant before the change if that skips it *)
Ends(z, t, phase, size, a) ==
  LET end == End(Wall(z, t), phase, size) IN
  /\ (end + 1 + phase) % size = 0
  /\ t <= a.instant
  /\ IF Skipped(z, end) THEN a.instant = -1 ELSE Wall(z, a.instant) = end
EndOfIsRight ==
  call.op = "endOf" => Ends(call.zone, call.at, call.phase, call.size, answer)

(* The wall clock is the nearest start of a unit.  An instant is as near as that if the offset stays, *)
(* and not at the end of a repeated hour (repros/bugs/data-datetime-nearest-repeated-hour.ts).         *)
IsNearest(z, t, phase, size, a) ==
  LET w == Wall(z, t)
      nearest == Nearest(w, phase, size)
  IN  /\ (nearest + phase) % size = 0
      /\ 2 * (nearest - w) <= size /\ 2 * (w - nearest) < size
      /\ ~Skipped(z, nearest) =>
           /\ Wall(z, a.instant) = nearest
           /\ Offset(z, a.instant) = Offset(z, t) => a.instant - t = nearest - w
NearestIsRight ==
  call.op = "nearest" => IsNearest(call.zone, call.at, call.phase, call.size, answer)
=============================================================================
