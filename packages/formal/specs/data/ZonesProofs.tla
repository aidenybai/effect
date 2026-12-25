---------------------------- MODULE ZonesProofs ----------------------------
EXTENDS Zones, DivisionProofs

LEMMA OffsetCases ==
  ASSUME NEW z, IsZone(z), NEW t \in Int
  PROVE  /\ Offset(z, t) \in Int /\ -Day < Offset(z, t) /\ Offset(z, t) < Day
         /\ t < 0 => Offset(z, t) = z.before
         /\ t >= 0 => Offset(z, t) = z.after
         /\ Wall(z, t) = t + Offset(z, t) /\ Wall(z, t) \in Int
  BY DEF IsZone, Offset, Wall, Day

THEOREM SkippedHasNoInstant ==
  ASSUME NEW z, IsZone(z), NEW w \in Int
  PROVE  /\ Skipped(z, w) <=> \A t \in Int : Wall(z, t) # w
         /\ \A t \in Int : Wall(z, t) = w => t \in Instants(z, w)
         /\ Repeated(z, w) <=> \E s, t \in Int : s # t /\ Wall(z, s) = w /\ Wall(z, t) = w
<1>1. \A t \in Int : Wall(z, t) = w <=> (t < 0 /\ t = w - z.before) \/ (t >= 0 /\ t = w - z.after)
  BY OffsetCases DEF IsZone
<1>2. w - z.before \in Int /\ w - z.after \in Int /\ z.before \in Int /\ z.after \in Int /\ z.before # z.after
  BY DEF IsZone
<1>3. Skipped(z, w) <=> \A t \in Int : Wall(z, t) # w
  BY <1>1, <1>2 DEF Skipped
<1>4. \A t \in Int : Wall(z, t) = w => t \in Instants(z, w)
  BY <1>1 DEF Instants
<1>5. Repeated(z, w) <=> \E s, t \in Int : s # t /\ Wall(z, s) = w /\ Wall(z, t) = w
  <2>1. ASSUME Repeated(z, w)
        PROVE  Wall(z, w - z.before) = w /\ Wall(z, w - z.after) = w /\ w - z.before # w - z.after
    BY <1>1, <1>2, <2>1 DEF Repeated
  <2>2. ASSUME NEW s \in Int, NEW t \in Int, s # t, Wall(z, s) = w, Wall(z, t) = w PROVE Repeated(z, w)
    BY <1>1, <1>2, <2>2 DEF Repeated
  <2> QED BY <1>2, <2>1, <2>2
<1> QED BY <1>3, <1>4, <1>5

(* The offsets that the source finds a day before and a day after are the two of the zone, or the one that counts *)
LEMMA Around ==
  ASSUME NEW z, IsZone(z), NEW w \in Int
  PROVE  LET b == Offset(z, w - Day)  a == Offset(z, w + Day) IN
         \/ b = z.before /\ a = z.after
         \/ b = a /\ a = z.before /\ w - z.before < 0 /\ w - z.after < 0
         \/ b = a /\ a = z.after /\ w - z.before >= 0 /\ w - z.after >= 0
<1>1. w - Day \in Int /\ w + Day \in Int /\ w - Day < w + Day /\ Day \in Int
  BY DEF Day
<1>2. (w - Day < 0 \/ w - Day >= 0) /\ (w + Day < 0 \/ w + Day >= 0)
  BY <1>1
<1>3. -Day < z.before /\ z.before < Day /\ -Day < z.after /\ z.after < Day /\ z.before \in Int /\ z.after \in Int
  BY DEF IsZone
<1>4. CASE w - Day >= 0
  BY <1>1, <1>3, <1>4, OffsetCases
<1>5. CASE w + Day < 0
  BY <1>1, <1>3, <1>5, OffsetCases
<1>6. CASE w - Day < 0 /\ w + Day >= 0
  BY <1>1, <1>6, OffsetCases
<1> QED BY <1>1, <1>2, <1>4, <1>5, <1>6

AllChoices == Choices \cup {"endOf"}

THEOREM ResolveIsPromised ==
  ASSUME NEW z, IsZone(z), NEW w \in Int, NEW choice \in AllChoices
  PROVE  Resolves(z, w, choice, Resolve(z, w, choice))
<1> DEFINE b == Offset(z, w - Day)  a == Offset(z, w + Day)  p == w - z.before  q == w - z.after
           r == Resolve(z, w, choice)
<1>1. /\ z.before \in Int /\ z.after \in Int /\ z.before # z.after /\ p \in Int /\ q \in Int
      /\ p - q = z.after - z.before
  BY DEF IsZone
<1>2. /\ Offset(z, p) = (IF p < 0 THEN z.before ELSE z.after) /\ Offset(z, q) = (IF q < 0 THEN z.before ELSE z.after)
      /\ Wall(z, p) = p + Offset(z, p) /\ Wall(z, q) = q + Offset(z, q)
  BY <1>1 DEF Offset, Wall
<1>3. \A t \in Int : At(t).instant = t
  BY DEF At
<1>4. (Skipped(z, w) <=> p >= 0 /\ q < 0) /\ (Repeated(z, w) <=> p < 0 /\ q >= 0)
  BY <1>1 DEF Skipped, Repeated
<1>5. (p < 0 <=> Wall(z, p) = w) /\ (q >= 0 <=> Wall(z, q) = w)
  <2>1. p + z.before = w /\ p + z.after # w /\ q + z.after = w /\ q + z.before # w
    BY z.before \in Int, z.after \in Int, z.before # z.after, w \in Int DEF IsZone
  <2> HIDE DEF p, q
  <2> QED BY <1>1, <1>2, <2>1
<1>6. Instants(z, w) = {t \in {p, q} : Wall(z, t) = w}
  BY DEF Instants
<1>7. \A t \in Instants(z, w) : (t = p /\ p < 0) \/ (t = q /\ q >= 0)
  BY <1>5, <1>6
<1>8. (p < 0 => p \in Instants(z, w)) /\ (q >= 0 => q \in Instants(z, w))
  BY <1>5, <1>6
<1>9. CASE ~(b = z.before /\ a = z.after)
  <2>1. b = a /\ ((a = z.before /\ p < 0 /\ q < 0) \/ (a = z.after /\ p >= 0 /\ q >= 0))
    BY <1>9, Around
  <2>2. r = At(w - b)
    BY <2>1 DEF Resolve
  <2>3. CASE a = z.before /\ p < 0 /\ q < 0
    <3>1. r = At(p) /\ ~Skipped(z, w) /\ ~Repeated(z, w)
      BY <1>1, <1>4, <2>1, <2>2, <2>3
    <3>2. \A t \in Instants(z, w) : t = p
      BY <1>1, <1>7, <2>3
    <3> QED BY <1>1, <1>3, <1>8, <2>3, <3>1, <3>2 DEF Resolves
  <2>4. CASE a = z.after /\ p >= 0 /\ q >= 0
    <3>1. r = At(q) /\ ~Skipped(z, w) /\ ~Repeated(z, w)
      BY <1>1, <1>4, <2>1, <2>2, <2>4
    <3>2. \A t \in Instants(z, w) : t = q
      BY <1>1, <1>7, <2>4
    <3> QED BY <1>1, <1>3, <1>8, <2>4, <3>1, <3>2 DEF Resolves
  <2> QED BY <2>1, <2>3, <2>4
<1>10. CASE b = z.before /\ a = z.after /\ z.before < z.after
  <2>1. q < p /\ b # a /\ b < a
    BY <1>1, <1>10
  <2>2. CASE q >= 0
    <3>1. Offset(z, w - a) = a
      BY <1>1, <1>2, <1>10, <2>2
    <3>2. r = At(q)
      BY <1>10, <2>1, <3>1 DEF Resolve
    <3>3. ~Skipped(z, w) /\ ~Repeated(z, w) /\ \A t \in Instants(z, w) : t = q
      BY <1>1, <1>4, <1>7, <2>1, <2>2
    <3> QED BY <1>1, <1>3, <1>8, <2>2, <3>2, <3>3 DEF Resolves
  <2>3. CASE q < 0 /\ p < 0
    <3>1. Offset(z, w - a) # a /\ w = Wall(z, w - b)
      BY <1>1, <1>2, <1>10, <2>3
    <3>2. r = At(p)
      BY <1>10, <2>1, <3>1 DEF Resolve
    <3>3. ~Skipped(z, w) /\ ~Repeated(z, w) /\ \A t \in Instants(z, w) : t = p
      BY <1>1, <1>4, <1>7, <2>1, <2>3
    <3> QED BY <1>1, <1>3, <1>8, <2>3, <3>2, <3>3 DEF Resolves
  <2>4. CASE q < 0 /\ p >= 0
    <3>1. Offset(z, w - a) # a /\ w # Wall(z, w - b)
      BY <1>1, <1>2, <1>10, <2>4
    <3>2. r = CASE choice = "reject" -> Rejected
                [] choice = "earlier" -> At(q)
                [] choice = "endOf" -> At(BeforeGap)
                [] choice \in {"compatible", "later"} -> At(p)
      BY <1>10, <2>1, <3>1 DEF Resolve
    <3>3. Skipped(z, w)
      BY <1>4, <2>4
    <3> QED BY <1>1, <1>3, <2>4, <3>2, <3>3 DEF Resolves, BeforeGap, AllChoices, Choices
  <2> QED BY <1>1, <2>2, <2>3, <2>4
<1>11. CASE b = z.before /\ a = z.after /\ z.after < z.before
  <2>1. p < q /\ b # a /\ ~(b < a) /\ (w - b) + (b - a) = q
    BY <1>1, <1>11
  <2>2. CASE p >= 0
    <3>1. Offset(z, w - b) # b
      BY <1>1, <1>2, <1>11, <2>2
    <3>2. r = At(q)
      BY <1>11, <2>1, <3>1 DEF Resolve
    <3>3. ~Skipped(z, w) /\ ~Repeated(z, w) /\ \A t \in Instants(z, w) : t = q
      BY <1>1, <1>4, <1>7, <2>1, <2>2
    <3> QED BY <1>1, <1>3, <1>8, <2>1, <2>2, <3>2, <3>3 DEF Resolves
  <2>3. CASE p < 0 /\ q < 0
    <3>1. Offset(z, w - b) = b /\ Offset(z, (w - b) + (b - a)) = b
      BY <1>1, <1>2, <1>11, <2>1, <2>3
    <3>2. r = At(p)
      BY <1>11, <2>1, <3>1 DEF Resolve
    <3>3. ~Skipped(z, w) /\ ~Repeated(z, w) /\ \A t \in Instants(z, w) : t = p
      BY <1>1, <1>4, <1>7, <2>1, <2>3
    <3> QED BY <1>1, <1>3, <1>8, <2>3, <3>2, <3>3 DEF Resolves
  <2>4. CASE p < 0 /\ q >= 0
    <3>1. Offset(z, w - b) = b /\ Offset(z, (w - b) + (b - a)) # b
      BY <1>1, <1>2, <1>11, <2>1, <2>4
    <3>2. r = IF choice \in {"earlier", "compatible"} THEN At(p)
              ELSE IF choice = "reject" THEN Rejected ELSE At(q)
      BY <1>11, <2>1, <3>1 DEF Resolve
    <3>3. ~Skipped(z, w) /\ Repeated(z, w)
      BY <1>1, <1>4, <2>1, <2>4
    <3>4. \A t \in Instants(z, w) : p <= t /\ t <= q
      BY <1>1, <1>7, <2>1
    <3>5. p \in Instants(z, w) /\ q \in Instants(z, w)
      BY <1>8, <2>4
    <3> QED BY <1>1, <1>3, <3>2, <3>3, <3>4, <3>5 DEF Resolves, AllChoices, Choices
  <2> QED BY <1>1, <2>2, <2>3, <2>4
<1> QED BY <1>1, <1>9, <1>10, <1>11

(* Every instant comes back from its wall clock, with the choice of its side of the change *)
THEOREM RoundTrip ==
  ASSUME NEW z, IsZone(z), NEW t \in Int
  PROVE  Resolve(z, Wall(z, t), IF t < 0 THEN "earlier" ELSE "later") = At(t)
<1> DEFINE w == Wall(z, t)  choice == IF t < 0 THEN "earlier" ELSE "later"  r == Resolve(z, w, choice)
<1>1. w \in Int /\ choice \in AllChoices /\ choice # "reject" /\ (t < 0 => choice = "earlier") /\ (t >= 0 => choice = "later")
  BY OffsetCases DEF AllChoices, Choices
<1>2. ~Skipped(z, w) /\ t \in Instants(z, w)
  BY <1>1, SkippedHasNoInstant
<1>3. Resolves(z, w, choice, r)
  BY <1>1, ResolveIsPromised
<1>4. /\ r = At(r.instant) /\ r.instant \in Instants(z, w)
      /\ (t < 0 => r.instant <= t) /\ (t >= 0 => r.instant >= t)
  BY <1>1, <1>2, <1>3 DEF Resolves
<1>5. r.instant \in Int /\ Wall(z, r.instant) = Wall(z, t)
  BY <1>1, <1>4 DEF Instants, IsZone
<1> HIDE DEF r
<1>6. r.instant = t
  BY <1>4, <1>5, OffsetCases
<1> QED BY <1>4, <1>6 DEF r

-----------------------------------------------------------------------------
LEMMA StartFacts ==
  ASSUME NEW w \in Int, NEW phase \in Nat, NEW size \in Nat, size > 0
  PROVE  LET start == Start(w, phase, size) IN
         /\ start \in Int /\ start <= w /\ w < start + size
         /\ (start + phase) % size = 0 /\ (start + size + phase) % size = 0
         /\ End(w, phase, size) = start + size - 1 /\ End(w, phase, size) \in Int
<1> DEFINE v == w + phase  m == v % size  q == v \div size  start == Start(w, phase, size)
<1>1. v \in Int /\ v = q * size + m /\ q \in Int /\ m \in 0..(size - 1)
  BY DivMod
<1>2. start = w - m
  BY DEF Start
<1>3. \A i \in Int : (i * size) % size = 0
  <2> SUFFICES ASSUME NEW i \in Int PROVE (i * size) % size = 0
    OBVIOUS
  <2>1. i * size \in Int
    OBVIOUS
  <2>2. i * size = ((i * size) \div size) * size + ((i * size) % size) /\ (i * size) \div size \in Int
        /\ (i * size) % size \in 0..(size - 1)
    BY <2>1, DivMod
  <2>3. i * size + 0 = ((i * size) \div size) * size + ((i * size) % size) /\ 0 \in 0..(size - 1)
    BY <2>1, <2>2
  <2> QED BY <2>2, <2>3, DivModUnique
<1> HIDE DEF m, q
<1>4. q * size \in Int /\ (q + 1) * size = q * size + size
  BY <1>1
<1>5. start + phase = q * size /\ start + size + phase = (q + 1) * size
  BY <1>1, <1>2, <1>4
<1>6. start \in Int /\ start <= w /\ w < start + size
  BY <1>1, <1>2
<1>7. End(w, phase, size) = start + size - 1
  BY DEF End
<1> QED BY <1>1, <1>3, <1>5, <1>6, <1>7

(* What holds for both ways to come back to an instant *)
LEMMA RoundCases ==
  ASSUME NEW z, IsZone(z), NEW t \in Int, NEW w \in Int, NEW size \in Nat,
         NEW choice \in AllChoices, choice # "reject"
  PROVE  LET r == Round(z, t, w, size, choice) IN
         \/ Resolves(z, w, choice, r)
         \/ r = At(w - Offset(z, t)) /\ Offset(z, w - Offset(z, t)) = Offset(z, t)
            /\ ~Skipped(z, w) /\ Wall(z, w - Offset(z, t)) = w
<1>1. CASE size >= Day
  BY <1>1, ResolveIsPromised DEF Round
<1>2. CASE ~(size >= Day)
  <2> DEFINE near == w - Offset(z, t)
  <2>1. near \in Int /\ Round(z, t, w, size, choice) = ResolveNear(z, t, w, choice)
    BY <1>2, OffsetCases DEF Round
  <2>2. CASE Offset(z, near) = Offset(z, t)
    <3>1. Round(z, t, w, size, choice) = At(near)
      BY <2>1, <2>2 DEF ResolveNear
    <3>2. Wall(z, near) = w
      BY <2>1, <2>2, OffsetCases
    <3> QED BY <2>1, <2>2, <3>1, <3>2, SkippedHasNoInstant
  <2>3. CASE Offset(z, near) # Offset(z, t)
    BY <2>1, <2>3, ResolveIsPromised DEF ResolveNear
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2

LEMMA Resolved ==
  ASSUME NEW z, IsZone(z), NEW w \in Int, NEW choice \in {"compatible", "endOf"}, NEW a, Resolves(z, w, choice, a)
  PROVE  /\ Skipped(z, w) => a.instant = (IF choice = "endOf" THEN -1 ELSE w - z.before)
                             /\ (choice = "compatible" => a.instant >= 0)
         /\ ~Skipped(z, w) =>
              /\ a.instant \in Int /\ Wall(z, a.instant) = w
              /\ choice = "compatible" => \A t \in Int : Wall(z, t) = w => a.instant <= t
              /\ choice = "endOf" => \A t \in Int : Wall(z, t) = w => a.instant >= t
<1>1. CASE Skipped(z, w)
  <2>1. choice = "compatible" => a = At(w - z.before) /\ a.instant >= 0
    BY <1>1 DEF Resolves
  <2>2. choice = "endOf" => a = At(-1)
    BY <1>1 DEF Resolves
  <2> QED BY <1>1, <2>1, <2>2 DEF At
<1>2. CASE ~Skipped(z, w)
  <2>1. /\ a.instant \in Instants(z, w)
        /\ choice = "compatible" => \A t \in Instants(z, w) : a.instant <= t
        /\ choice = "endOf" => \A t \in Instants(z, w) : a.instant >= t
    BY <1>2 DEF Resolves
  <2>2. a.instant \in Int /\ Wall(z, a.instant) = w
    BY <2>1 DEF Instants, IsZone
  <2> QED BY <1>2, <2>1, <2>2, SkippedHasNoInstant
<1> QED BY <1>1, <1>2

THEOREM StartOfIsPromised ==
  ASSUME NEW z, IsZone(z), NEW t \in Int, NEW phase \in Nat, NEW size \in Nat, size > 0
  PROVE  Starts(z, t, phase, size, StartOf(z, t, phase, size))
<1> DEFINE w == Wall(z, t)  start == Start(w, phase, size)  r == StartOf(z, t, phase, size)
<1>1. w \in Int /\ w = t + Offset(z, t) /\ Offset(z, t) \in Int
  BY OffsetCases
<1>2. start \in Int /\ start <= w /\ (start + phase) % size = 0
  BY <1>1, StartFacts
<1>3. r = Round(z, t, start, size, "compatible")
  BY DEF StartOf
<1>4. \A u \in Int : At(u).instant = u
  BY DEF At
<1> HIDE DEF start, w, r
<1>5. CASE Resolves(z, start, "compatible", r)
  <2>1. CASE Skipped(z, start)
    BY <1>2, <1>5, <2>1, Resolved DEF Starts, start, w, r
  <2>2. CASE ~Skipped(z, start)
    <3>1. r.instant \in Int /\ Wall(z, r.instant) = start /\ \A u \in Int : Wall(z, u) = start => r.instant <= u
      BY <1>2, <1>5, <2>2, Resolved
    <3>2. r.instant <= t
      <4>1. CASE r.instant < 0 /\ t < 0
        BY <1>1, <1>2, <3>1, <4>1, OffsetCases DEF w
      <4>2. CASE r.instant >= 0 /\ t >= 0
        BY <1>1, <1>2, <3>1, <4>2, OffsetCases DEF w
      <4>3. CASE r.instant < 0 /\ t >= 0
        BY <3>1, <4>3
      (* The start is before the change too, as it isn't skipped *)
      <4>4. CASE r.instant >= 0 /\ t < 0
        <5>1. start - z.before \in Int /\ start - z.before <= t /\ start - z.before < 0
          BY <1>1, <1>2, <4>4, OffsetCases DEF IsZone
        <5>2. Wall(z, start - z.before) = start
          BY <1>2, <5>1, OffsetCases DEF IsZone
        <5> QED BY <3>1, <5>1, <5>2
      <4> QED BY <3>1, <4>1, <4>2, <4>3, <4>4
    <3> QED BY <1>2, <2>2, <3>1, <3>2 DEF Starts, start, w, r
  <2> QED BY <2>1, <2>2
<1>6. CASE r = At(start - Offset(z, t)) /\ ~Skipped(z, start) /\ Wall(z, start - Offset(z, t)) = start
  <2>1. r.instant = start - Offset(z, t) /\ r.instant <= t
    BY <1>1, <1>2, <1>4, <1>6
  <2> QED BY <1>2, <1>6, <2>1 DEF Starts, start, w, r
<1> QED BY <1>2, <1>3, <1>5, <1>6, RoundCases DEF AllChoices, Choices

THEOREM EndOfIsPromised ==
  ASSUME NEW z, IsZone(z), NEW t \in Int, NEW phase \in Nat, NEW size \in Nat, size > 0
  PROVE  Ends(z, t, phase, size, EndOf(z, t, phase, size))
<1> DEFINE w == Wall(z, t)  end == End(w, phase, size)  r == EndOf(z, t, phase, size)
<1>1. w \in Int /\ w = t + Offset(z, t) /\ Offset(z, t) \in Int
  BY OffsetCases
<1>2. end \in Int /\ w <= end /\ (end + 1 + phase) % size = 0
  <2> DEFINE start == Start(w, phase, size)
  <2>1. /\ start \in Int /\ w < start + size /\ (start + size + phase) % size = 0
        /\ end = start + size - 1 /\ end \in Int
    BY <1>1, StartFacts
  <2> HIDE DEF start, end
  <2>2. end + 1 + phase = start + size + phase /\ w <= end
    BY <1>1, <2>1
  <2> QED BY <2>1, <2>2
<1>3. r = Round(z, t, end, size, "endOf")
  BY DEF EndOf
<1>4. \A u \in Int : At(u).instant = u
  BY DEF At
<1> HIDE DEF end, w, r
<1>5. CASE Resolves(z, end, "endOf", r)
  <2>1. CASE Skipped(z, end)
    <3>1. r.instant = -1
      BY <1>2, <1>5, <2>1, Resolved
    (* After the change, the wall clock is after the skipped end *)
    <3>2. t < 0
      BY <1>1, <1>2, <2>1, OffsetCases DEF Skipped, IsZone
    <3> QED BY <1>2, <2>1, <3>1, <3>2 DEF Ends, end, w, r
  <2>2. CASE ~Skipped(z, end)
    <3>1. r.instant \in Int /\ Wall(z, r.instant) = end /\ \A u \in Int : Wall(z, u) = end => r.instant >= u
      BY <1>2, <1>5, <2>2, Resolved
    <3>2. t <= r.instant
      <4>1. CASE r.instant < 0 /\ t < 0
        BY <1>1, <1>2, <3>1, <4>1, OffsetCases DEF w
      <4>2. CASE r.instant >= 0 /\ t >= 0
        BY <1>1, <1>2, <3>1, <4>2, OffsetCases DEF w
      <4>3. CASE r.instant >= 0 /\ t < 0
        BY <3>1, <4>3
      <4>4. CASE r.instant < 0 /\ t >= 0
        <5>1. end - z.after \in Int /\ end - z.after >= t /\ end - z.after >= 0
          BY <1>1, <1>2, <4>4, OffsetCases DEF IsZone
        <5>2. Wall(z, end - z.after) = end
          BY <1>2, <5>1, OffsetCases DEF IsZone
        <5> QED BY <3>1, <5>1, <5>2
      <4> QED BY <3>1, <4>1, <4>2, <4>3, <4>4
    <3> QED BY <1>2, <2>2, <3>1, <3>2 DEF Ends, end, w, r
  <2> QED BY <2>1, <2>2
<1>6. CASE r = At(end - Offset(z, t)) /\ ~Skipped(z, end) /\ Wall(z, end - Offset(z, t)) = end
  <2>1. r.instant = end - Offset(z, t) /\ t <= r.instant
    BY <1>1, <1>2, <1>4, <1>6
  <2> QED BY <1>2, <1>6, <2>1 DEF Ends, end, w, r
<1> QED BY <1>2, <1>3, <1>5, <1>6, RoundCases DEF AllChoices, Choices

THEOREM NearestIsPromised ==
  ASSUME NEW z, IsZone(z), NEW t \in Int, NEW phase \in Nat, NEW size \in Nat, size > 0
  PROVE  IsNearest(z, t, phase, size, NearestOf(z, t, phase, size))
<1> DEFINE w == Wall(z, t)  n == Nearest(w, phase, size)  r == NearestOf(z, t, phase, size)
<1>1. w \in Int /\ w = t + Offset(z, t) /\ Offset(z, t) \in Int
  BY OffsetCases
<1>2. n \in Int /\ (n + phase) % size = 0 /\ 2 * (n - w) <= size /\ 2 * (w - n) < size
  <2> DEFINE start == Start(w, phase, size)
  <2>1. /\ start \in Int /\ start <= w /\ w < start + size
        /\ (start + phase) % size = 0 /\ (start + size + phase) % size = 0
    BY <1>1, StartFacts
  <2>2. n = IF w - start < (start + size) - w THEN start ELSE start + size
    BY DEF Nearest
  <2> HIDE DEF start, n
  <2> QED BY <1>1, <2>1, <2>2
<1>3. r = Round(z, t, n, size, "compatible")
  BY DEF NearestOf
<1>4. \A u \in Int : At(u).instant = u
  BY DEF At
<1> HIDE DEF n, w, r
<1>5. ASSUME ~Skipped(z, n)
      PROVE  Wall(z, r.instant) = n /\ (Offset(z, r.instant) = Offset(z, t) => r.instant - t = n - w)
  <2>1. r.instant \in Int /\ Wall(z, r.instant) = n
    <3>1. CASE Resolves(z, n, "compatible", r)
      BY <1>2, <1>5, <3>1, Resolved
    <3>2. CASE r = At(n - Offset(z, t)) /\ Wall(z, n - Offset(z, t)) = n
      BY <1>1, <1>2, <1>4, <3>2
    <3> QED BY <1>2, <1>3, <3>1, <3>2, RoundCases DEF AllChoices, Choices
  <2>2. n = r.instant + Offset(z, r.instant) /\ Offset(z, r.instant) \in Int
    BY <2>1, OffsetCases
  <2> QED BY <1>1, <1>2, <2>1, <2>2
<1> QED BY <1>2, <1>5 DEF IsNearest, n, w, r

-----------------------------------------------------------------------------
Made == call \in Calls /\ answer = Answer(call)
Inv == call = NoCall \/ Made

LEMMA SignedInt == \A S : S \subseteq Nat => Signed(S) \subseteq Int
  BY DEF Signed

LEMMA ZonesAreZones == \A z \in ZoneSet : IsZone(z)
  BY ConstantsNat DEF ZoneSet, Signed, IsZone, Day

LEMMA MadeResolve == Made => ResolveIsRight
<1> SUFFICES ASSUME Made, call.op = "resolve" PROVE Resolves(call.zone, WallOf(call), call.choice, answer)
  BY DEF ResolveIsRight
<1>1. call.zone \in ZoneSet /\ call.delta \in Signed(Deltas) /\ call.choice \in Choices
  BY DEF Made, Calls
<1>2. IsZone(call.zone) /\ WallOf(call) \in Int /\ call.choice \in AllChoices
  BY <1>1, ZonesAreZones, SignedInt, ConstantsNat DEF WallOf, IsZone, AllChoices
<1>3. answer = Resolve(call.zone, WallOf(call), call.choice)
  BY DEF Made, Answer
<1> QED BY <1>2, <1>3, ResolveIsPromised

LEMMA MadeRound ==
  ASSUME Made, call.op \in {"startOf", "endOf", "nearest"}
  PROVE  /\ IsZone(call.zone) /\ call.at \in Int /\ call.phase \in Nat /\ call.size \in Nat /\ call.size > 0
<1>1. call.zone \in ZoneSet /\ call.at \in Signed(Deltas) /\ call.phase \in Phases /\ call.size \in Sizes
  BY DEF Made, Calls
<1> QED BY <1>1, ZonesAreZones, SignedInt, ConstantsNat DEF Sizes, Day

THEOREM Safe == Spec => [](ResolveIsRight /\ StartOfIsRight /\ EndOfIsRight /\ NearestIsRight)
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Inv, Made, Next, Answer
<1>3. Made => StartOfIsRight
  BY MadeRound, StartOfIsPromised DEF StartOfIsRight, Made, Answer
<1>4. Made => EndOfIsRight
  BY MadeRound, EndOfIsPromised DEF EndOfIsRight, Made, Answer
<1>5. Made => NearestIsRight
  BY MadeRound, NearestIsPromised DEF NearestIsRight, Made, Answer
<1>6. Inv => ResolveIsRight /\ StartOfIsRight /\ EndOfIsRight /\ NearestIsRight
  <2>1. call = NoCall => call.op = "none"
    BY DEF NoCall
  <2> QED BY <2>1, <1>3, <1>4, <1>5, MadeResolve
          DEF Inv, ResolveIsRight, StartOfIsRight, EndOfIsRight, NearestIsRight
<1> QED BY <1>1, <1>2, <1>6, PTL DEF Spec
=============================================================================
