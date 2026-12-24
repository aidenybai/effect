------------------------- MODULE LineFramingProofs ---------------------------
EXTENDS LineFraming, NaturalsInduction, SequenceTheorems, TLAPS

THEOREM Invariance == Spec => []Inv
<1>1. Init => Inv
  BY Types DEF Init, Inv, AreLines, EndOf
<1>2. ASSUME Inv, [Next]_vars PROVE Inv'
  <2>1. CASE Receive
    <3>1. AreLines(lines', start')
      BY <1>2, <2>1 DEF Receive, Inv
    <3> QED BY <1>2, <2>1, <3>1, Types DEF Receive, Inv, AreLines, EndOf, IsBreak, NoBreak
  <2>2. CASE TakeLine
    <3>1. PICK i \in start + 1..received:
            /\ IsBreak(i) /\ NoBreak(start + 1, i - 1)
            /\ lines' = Append(lines, [first |-> start + 1, end |-> i]) /\ start' = i
      BY <2>2 DEF TakeLine
    <3> DEFINE line == [first |-> start + 1, end |-> i]
               n == Len(lines)
    <3>2. lines \in Seq(Line) /\ n \in Nat /\ line \in Line /\ EndOf(lines, n) = start
      BY <1>2, <3>1, Types DEF Inv, AreLines, Line
    <3>3. /\ Len(lines') = n + 1 /\ lines' \in Seq(Line)
          /\ lines'[n + 1] = line
          /\ \A k \in 1..n: lines'[k] = lines[k]
      BY <3>1, <3>2
    <3>4. \A k \in 0..n: EndOf(lines', k) = EndOf(lines, k)
      BY <3>2, <3>3 DEF EndOf
    <3>5. ASSUME NEW k \in 1..n + 1
          PROVE  /\ lines'[k].first = EndOf(lines', k - 1) + 1
                 /\ lines'[k].first <= lines'[k].end
                 /\ IsBreak(lines'[k].end)
                 /\ NoBreak(lines'[k].first, lines'[k].end - 1)
      <4>1. CASE k = n + 1
        BY <1>2, <3>1, <3>2, <3>3, <3>4, <4>1 DEF Inv
      <4>2. CASE k \in 1..n
        BY <1>2, <3>2, <3>3, <3>4, <4>2 DEF Inv, AreLines
      <4> QED BY <3>2, <4>1, <4>2
    <3>6. EndOf(lines', n + 1) = i
      BY <3>2, <3>3 DEF EndOf
    <3>7. AreLines(lines', i)
      BY <3>3, <3>5, <3>6 DEF AreLines
    <3> QED BY <1>2, <2>2, <3>1, <3>7, Types DEF Inv, TakeLine, AreLines, EndOf, IsBreak, NoBreak
  <2>3. CASE UNCHANGED vars
    BY <1>2, <2>3 DEF vars, Inv, AreLines, EndOf, IsBreak, NoBreak
  <2> QED BY <1>2, <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

(* The first lines of two readers are the same. *)
LEMMA SameLines ==
  ASSUME NEW a, NEW b, NEW m \in Nat, NEW n \in Nat, AreLines(a, m), AreLines(b, n)
  PROVE  \A k \in Nat: k <= Len(a) /\ k <= Len(b) => EndOf(a, k) = EndOf(b, k) /\ (k > 0 => a[k] = b[k])
<1> DEFINE P(k) == k <= Len(a) /\ k <= Len(b) => EndOf(a, k) = EndOf(b, k) /\ (k > 0 => a[k] = b[k])
<1>1. P(0)
  BY DEF EndOf
<1>2. ASSUME NEW k \in Nat, P(k) PROVE P(k + 1)
  <2> SUFFICES ASSUME k + 1 <= Len(a), k + 1 <= Len(b)
               PROVE  EndOf(a, k + 1) = EndOf(b, k + 1) /\ a[k + 1] = b[k + 1]
    OBVIOUS
  <2> DEFINE x == a[k + 1]
             y == b[k + 1]
  <2>1. k + 1 \in 1..Len(a) /\ k + 1 \in 1..Len(b)
    BY DEF AreLines
  <2>2. x \in Line /\ y \in Line
    BY <2>1 DEF AreLines
  <2>3. x.first = EndOf(a, k) + 1 /\ y.first = EndOf(b, k) + 1 /\ EndOf(a, k) = EndOf(b, k)
    BY <1>2, <2>1 DEF AreLines
  <2>4. /\ x.first <= x.end /\ IsBreak(x.end) /\ NoBreak(x.first, x.end - 1)
        /\ y.first <= y.end /\ IsBreak(y.end) /\ NoBreak(y.first, y.end - 1)
    BY <2>1 DEF AreLines
  <2>5. x.end = y.end
    <3>1. x.first \in Int /\ x.end \in Int /\ y.end \in Int /\ x.first = y.first
      BY <2>2, <2>3 DEF Line
    <3>2. ~(x.end < y.end) /\ ~(y.end < x.end)
      BY <2>4, <3>1 DEF NoBreak
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3, <2>5 DEF EndOf, Line
<1> HIDE DEF P
<1>3. \A k \in Nat: P(k)
  BY <1>1, <1>2, NatInduction
<1> QED BY <1>3 DEF P

(* Two readers that are done have the same lines, so the chunks don't matter. *)
THEOREM SplitInvariance ==
  ASSUME NEW a, NEW b, NEW m \in 0..Len(Text), NEW n \in 0..Len(Text), AreLines(a, m), AreLines(b, n),
         NoBreak(m + 1, Len(Text)), NoBreak(n + 1, Len(Text))
  PROVE  a = b
<1>1. ASSUME NEW x, NEW y, NEW i \in 0..Len(Text), NEW j \in 0..Len(Text), AreLines(x, i), AreLines(y, j),
             NoBreak(i + 1, Len(Text)), Len(x) < Len(y)
      PROVE FALSE
  <2> DEFINE k == Len(x)
  <2>1. k \in Nat /\ k + 1 \in 1..Len(y) /\ Len(Text) \in Nat
    BY <1>1, Types DEF AreLines
  <2>2. EndOf(y, k) = i
    BY <1>1, <2>1, SameLines DEF AreLines
  <2>3. y[k + 1] \in Line /\ y[k + 1].first = i + 1 /\ y[k + 1].first <= y[k + 1].end /\ IsBreak(y[k + 1].end)
    BY <1>1, <2>1, <2>2 DEF AreLines
  <2>4. y[k + 1].end \in i + 1..Len(Text)
    BY <2>1, <2>3 DEF Line
  <2> QED BY <1>1, <2>3, <2>4 DEF NoBreak
<1>2. Len(a) \in Nat /\ Len(b) \in Nat /\ a \in Seq(Line) /\ b \in Seq(Line)
  BY DEF AreLines
<1>3. Len(a) = Len(b)
  <2>1. ~(Len(a) < Len(b))
    BY <1>1
  <2>2. ~(Len(b) < Len(a))
    BY <1>1
  <2> QED BY <1>2, <2>1, <2>2
<1>4. \A k \in 1..Len(a): a[k] = b[k]
  BY <1>2, <1>3, SameLines, Types
<1> QED BY <1>2, <1>3, <1>4
=============================================================================
