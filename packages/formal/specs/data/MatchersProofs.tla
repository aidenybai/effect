--------------------------- MODULE MatchersProofs ---------------------------
EXTENDS Matchers, NaturalsInduction, TLAPS

LEMMA FirstIs ==
  ASSUME NEW cs \in Seq(Cases), NEW x \in Inputs
  PROVE  /\ First(cs, x) \in 0..Len(cs)
         /\ First(cs, x) # 0 => /\ Matches(cs[First(cs, x)], x)
                                /\ \A i \in 1..Len(cs) : Matches(cs[i], x) => First(cs, x) <= i
         /\ First(cs, x) = 0 => \A i \in 1..Len(cs) : ~Matches(cs[i], x)
<1> DEFINE found == {i \in 1..Len(cs) : Matches(cs[i], x)}
<1>1. Len(cs) \in Nat OBVIOUS
<1>2. CASE found = {}
  <2>1. First(cs, x) = 0 BY <1>2 DEF First
  <2> QED BY <1>1, <1>2, <2>1
<1>3. CASE found # {}
  <2> DEFINE P(n) == n \in found
  <2>1. PICK n \in Nat : P(n) BY <1>3
  <2> HIDE DEF P
  <2>2. \E n \in Nat : P(n) /\ \A m \in 0..(n - 1) : ~P(m) BY <2>1, SmallestNatural, Isa
  <2>3. PICK n \in Nat : P(n) /\ \A m \in 0..(n - 1) : ~P(m) BY <2>2
  <2>4. n \in found /\ \A j \in found : n <= j
    <3>1. \A j \in found : j \in Nat /\ P(j) BY DEF P
    <3> QED BY <2>3, <3>1 DEF P
  <2>5. First(cs, x) = CHOOSE i \in found : \A j \in found : i <= j BY <1>3 DEF First
  <2>6. First(cs, x) \in found /\ \A j \in found : First(cs, x) <= j BY <2>4, <2>5
  <2> QED BY <1>1, <2>6
<1> QED BY <1>2, <1>3

LEMMA FirstOfAppend ==
  ASSUME NEW cs \in Seq(Cases), NEW c \in Cases, NEW x \in Inputs
  PROVE  First(Append(cs, c), x) =
           IF First(cs, x) # 0 THEN First(cs, x) ELSE IF Matches(c, x) THEN Len(cs) + 1 ELSE 0
<1> DEFINE more == Append(cs, c)
           f == First(cs, x)
           g == First(more, x)
           n == Len(cs)
<1>1. n \in Nat /\ more \in Seq(Cases) /\ Len(more) = n + 1 /\ more[n + 1] = c
      /\ \A i \in 1..n : more[i] = cs[i]
  OBVIOUS
<1>2. /\ f \in 0..n
      /\ f # 0 => Matches(cs[f], x) /\ \A i \in 1..n : Matches(cs[i], x) => f <= i
      /\ f = 0 => \A i \in 1..n : ~Matches(cs[i], x)
  BY FirstIs
<1>3. /\ g \in 0..(n + 1)
      /\ g # 0 => Matches(more[g], x) /\ \A i \in 1..(n + 1) : Matches(more[i], x) => g <= i
      /\ g = 0 => \A i \in 1..(n + 1) : ~Matches(more[i], x)
  BY <1>1, FirstIs
<1> HIDE DEF more, f, g, n
<1>4. CASE f # 0
  <2>1. f \in 1..n /\ f \in 1..(n + 1) /\ Matches(more[f], x) BY <1>1, <1>2, <1>4
  <2>2. g # 0 /\ g <= f BY <1>3, <2>1
  <2>3. g \in 1..n /\ Matches(cs[g], x) BY <1>1, <1>3, <2>1, <2>2
  <2>4. f <= g BY <1>2, <1>4, <2>3
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <2>2, <2>4 DEF more, f, g, n
<1>5. CASE f = 0 /\ Matches(c, x)
  <2>1. n + 1 \in 1..(n + 1) /\ Matches(more[n + 1], x) BY <1>1, <1>5
  <2>2. g # 0 BY <1>3, <2>1
  <2>3. g \notin 1..n BY <1>1, <1>2, <1>3, <1>5, <2>2
  <2>4. g = n + 1 BY <1>1, <1>3, <2>2, <2>3
  <2> QED BY <1>5, <2>4 DEF more, f, g, n
<1>6. CASE f = 0 /\ ~Matches(c, x)
  <2>1. \A i \in 1..(n + 1) : ~Matches(more[i], x)
    <3>1. \A i \in 1..(n + 1) : i \in 1..n \/ i = n + 1 BY <1>1
    <3> QED BY <1>1, <1>2, <1>6, <3>1
  <2>2. g = 0
    <3>1. g # 0 => g \in 1..(n + 1) BY <1>1, <1>3
    <3> QED BY <1>3, <2>1, <3>1
  <2> QED BY <1>6, <2>2 DEF more, f, g, n
<1> QED BY <1>4, <1>5, <1>6

Inv ==
  /\ cases \in Seq(Cases)
  /\ asked \in Inputs
  /\ decided = [x \in Inputs |-> First(cases, x)]
  /\ answer = First(cases, asked)

LEMMA InvHolds == Spec => []Inv
<1>1. Init => Inv
  <2> SUFFICES ASSUME Init PROVE Inv OBVIOUS
  <2>1. << >> \in Seq(Cases) /\ Len(<< >>) = 0 OBVIOUS
  <2>2. \A x \in Inputs : First(<< >>, x) = 0 BY <2>1, FirstIs
  <2> QED BY <2>1, <2>2 DEF Init, Inv
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
  <2>1. ASSUME NEW c \in Cases, Add(c) PROVE Inv'
    <3>1. cases' = Append(cases, c) /\ cases' \in Seq(Cases) BY <2>1 DEF Add, Inv
    <3>2. \A x \in Inputs : decided[x] = First(cases, x) BY DEF Inv
    <3>3. \A x \in Inputs :
            First(cases', x) = IF decided[x] # 0 THEN decided[x] ELSE IF Matches(c, x) THEN Len(cases) + 1 ELSE 0
      BY <3>1, <3>2, FirstOfAppend DEF Inv
    <3>4. decided' = [x \in Inputs |-> First(cases', x)] BY <2>1, <3>3 DEF Add
    <3> QED BY <2>1, <3>1, <3>4 DEF Add, Inv
  <2>2. ASSUME NEW x \in Inputs, Ask(x) PROVE Inv' BY <2>2 DEF Ask, Inv
  <2>3. CASE UNCHANGED vars BY <2>3 DEF vars, Inv
  <2> QED BY <2>1, <2>2, <2>3 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Spec => [](TypeOK /\ SameCase /\ FirstCaseWins /\ NoneMeansNone)
<1>1. Inv => TypeOK /\ SameCase /\ FirstCaseWins /\ NoneMeansNone
  <2> SUFFICES ASSUME Inv PROVE TypeOK /\ SameCase /\ FirstCaseWins /\ NoneMeansNone OBVIOUS
  <2>1. \A x \in Inputs :
          /\ decided[x] = First(cases, x)
          /\ decided[x] \in 0..Len(cases)
          /\ decided[x] # 0 => /\ Matches(cases[decided[x]], x)
                               /\ \A i \in 1..Len(cases) : Matches(cases[i], x) => decided[x] <= i
          /\ decided[x] = 0 => \A i \in 1..Len(cases) : ~Matches(cases[i], x)
    BY FirstIs DEF Inv
  <2>2. SameCase BY <2>1 DEF Inv, SameCase
  <2>3. TypeOK BY <2>1, <2>2 DEF Inv, TypeOK, SameCase
  <2>4. NoneMeansNone BY <2>1 DEF NoneMeansNone
  <2>5. FirstCaseWins
    <3> SUFFICES ASSUME NEW x \in Inputs, decided[x] # 0
        PROVE  /\ Matches(cases[decided[x]], x)
               /\ \A i \in 1..(decided[x] - 1) : ~Matches(cases[i], x)
      BY DEF FirstCaseWins
    <3>1. Len(cases) \in Nat BY DEF Inv
    <3>2. \A i \in 1..(decided[x] - 1) : i \in 1..Len(cases) /\ ~(decided[x] <= i) BY <2>1, <3>1
    <3> QED BY <2>1, <3>2
  <2> QED BY <2>2, <2>3, <2>4, <2>5
<1> QED BY <1>1, InvHolds, PTL

THEOREM Spec => IsStable
<1>1. Inv /\ [Next]_vars => [\A x \in Inputs : decided[x] # 0 => decided'[x] = decided[x]]_vars
  BY DEF Next, Add, Ask, vars
<1> QED BY <1>1, InvHolds, PTL DEF Spec, IsStable
=============================================================================
