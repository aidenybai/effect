------------------------ MODULE RoutePrecedenceProofs -------------------------
EXTENDS RoutePrecedence, NaturalsInduction, TLAPS

LEMMA Segments ==
  ASSUME NEW route \in Route, NEW i \in 1..Len(route)
  PROVE  /\ route[i] \in Segment
         /\ route[i].kind \in {Static, Param, Wildcard}
         /\ route[i].kind = Wildcard => i = Len(route)
  BY DEF Route, Segment, Static, Param, Wildcard

LEMMA Lengths == ASSUME NEW route \in Route PROVE Len(route) \in Nat /\ route \in Seq(Segment)
  BY DEF Route

(* Two routes that match one path and have the same kinds are the same. *)
LEMMA SameKinds ==
  ASSUME NEW a \in Route, NEW b \in Route, NEW path \in Seq(Text),
         Matches(a, path), Matches(b, path), \A i \in Nat: ~Differ(a, b, i)
  PROVE  a = b
<1> USE Lengths
<1>1. ASSUME NEW x \in Route, NEW y \in Route, Matches(x, path), Matches(y, path),
             \A i \in Nat: ~Differ(x, y, i), Len(x) < Len(y)
      PROVE FALSE
  <2>1. Len(y) <= Len(path) /\ Len(path) \in Nat
    BY <1>1 DEF Matches
  <2>2. EndsWithWildcard(x) /\ Len(x) \in 1..Len(x) /\ Len(x) \in 1..Len(y)
    BY <1>1, <2>1 DEF Matches, EndsWithWildcard
  <2>3. y[Len(x)].kind = Wildcard
    BY <1>1, <2>2 DEF Differ, EndsWithWildcard
  <2> QED BY <1>1, <2>2, <2>3, Segments
<1>2. Len(a) = Len(b)
  <2>1. \A i \in Nat: ~Differ(b, a, i)
    BY DEF Differ
  <2> QED BY <1>1, <2>1
<1>3. ASSUME NEW i \in 1..Len(a) PROVE a[i] = b[i]
  <2>1. a[i].kind = b[i].kind
    BY <1>2 DEF Differ
  <2>2. a[i] \in Segment /\ b[i] \in Segment
    BY <1>2, Segments
  <2>3. a[i].kind = Static => a[i].text = b[i].text
    BY <1>2, <2>1 DEF Matches
  <2> QED BY <2>1, <2>2, <2>3 DEF Segment, Static, Param, Wildcard
<1> QED BY <1>2, <1>3

THEOREM Total ==
  ASSUME NEW a \in Route, NEW b \in Route, NEW path \in Seq(Text),
         Matches(a, path), Matches(b, path), a # b
  PROVE  Before(a, b) \/ Before(b, a)
<1> USE Lengths
<1> DEFINE P(i) == Differ(a, b, i)
<1>1. PICK n \in Nat: P(n)
  BY SameKinds
<1>2. PICK first \in Nat: P(first) /\ \A i \in 0..first - 1: ~P(i)
  <2> HIDE DEF P
  <2> QED BY <1>1, SmallestNatural
<1>3. first \in 1..Len(a) /\ first \in 1..Len(b) /\ a[first].kind # b[first].kind
  BY <1>2 DEF Differ
<1>4. \A j \in 1..first - 1: a[j].kind = b[j].kind
  BY <1>2, <1>3 DEF Differ
<1>5. a[first].kind \in 0..2 /\ b[first].kind \in 0..2
  BY <1>3, Segments DEF Static, Param, Wildcard
<1> QED BY <1>3, <1>4, <1>5 DEF Before

THEOREM Asymmetric ==
  ASSUME NEW a \in Route, NEW b \in Route
  PROVE  ~(Before(a, b) /\ Before(b, a))
<1> SUFFICES ASSUME Before(a, b), Before(b, a) PROVE FALSE
  OBVIOUS
<1>1. PICK i \in 1..Len(a): i <= Len(b) /\ a[i].kind < b[i].kind /\ \A j \in 1..i - 1: a[j].kind = b[j].kind
  BY DEF Before
<1>2. PICK k \in 1..Len(b): k <= Len(a) /\ b[k].kind < a[k].kind /\ \A j \in 1..k - 1: b[j].kind = a[j].kind
  BY DEF Before
<1>3. a[i].kind \in 0..2 /\ b[i].kind \in 0..2 /\ a[k].kind \in 0..2 /\ b[k].kind \in 0..2
  BY <1>1, <1>2, Segments, Lengths DEF Static, Param, Wildcard
<1> QED BY <1>1, <1>2, <1>3, Lengths

(* So the order of the registrations can't matter. *)
THEOREM Unambiguous ==
  ASSUME NEW routes \in SUBSET Route, NEW path \in Seq(Text), NEW a, NEW b,
         Wins(a, routes, path), Wins(b, routes, path)
  PROVE  a = b
  BY Asymmetric DEF Wins

(* A route that matches is only passed over for one that comes before it. *)
THEOREM Complete ==
  ASSUME NEW routes \in SUBSET Route, NEW path \in Seq(Text), NEW a, Wins(a, routes, path),
         NEW other \in routes, Matches(other, path)
  PROVE  other = a \/ (Before(a, other) /\ ~Before(other, a))
  BY Asymmetric DEF Wins
=============================================================================
