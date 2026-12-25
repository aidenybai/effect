---------------------------- MODULE LogicProofs ----------------------------
EXTENDS Logic, NaturalsInduction, TLAPS

THEOREM BooleanAlgebra ==
  \A a, b, c \in BOOLEAN :
    /\ And(a, b) = And(b, a) /\ Or(a, b) = Or(b, a)
    /\ And(And(a, b), c) = And(a, And(b, c)) /\ Or(Or(a, b), c) = Or(a, Or(b, c))
    /\ And(a, Or(a, b)) = a /\ Or(a, And(a, b)) = a
    /\ And(a, Or(b, c)) = Or(And(a, b), And(a, c)) /\ Or(a, And(b, c)) = And(Or(a, b), Or(a, c))
    /\ And(TRUE, a) = a /\ Or(FALSE, a) = a /\ And(a, Not(a)) = FALSE /\ Or(a, Not(a)) = TRUE
  BY DEF And, Or, Not

THEOREM DeMorgan ==
  \A a, b \in BOOLEAN :
    /\ Not(Not(a)) = a
    /\ Nand(a, b) = Or(Not(a), Not(b)) /\ Nor(a, b) = And(Not(a), Not(b))
    /\ Implies(a, b) = Or(Not(a), b) /\ Implies(a, b) = Implies(Not(b), Not(a))
    /\ Xor(a, b) = And(Or(a, b), Nand(a, b)) /\ Eqv(a, b) = And(Implies(a, b), Implies(b, a))
  BY DEF And, Or, Not, Nand, Nor, Implies, Xor, Eqv

THEOREM XorIsAGroup ==
  \A a, b, c \in BOOLEAN :
    /\ Xor(Xor(a, b), c) = Xor(a, Xor(b, c)) /\ Xor(a, b) = Xor(b, a)
    /\ Xor(a, FALSE) = a /\ Xor(a, a) = FALSE
    /\ Eqv(Eqv(a, b), c) = Eqv(a, Eqv(b, c)) /\ Eqv(a, TRUE) = a
  BY DEF Xor, Eqv, Not

-----------------------------------------------------------------------------
Element(s, k) == s[Len(s) - (k - 1)]
Body(s, more, v, k) ==
  IF Element(s, k) = more THEN [value |-> v.value, read |-> v.read + 1]
  ELSE [value |-> Not(more), read |-> 1]

LEMMA LoopSteps ==
  ASSUME NEW s, NEW more
  PROVE  \E l : /\ Loop(s, more) = l[Len(s)]
                /\ l[0] = [value |-> more, read |-> 0]
                /\ \A k \in Nat \ {0} : l[k] = Body(s, more, l[k - 1], k)
<1> DEFINE zero == [value |-> more, read |-> 0]
           l == CHOOSE g : g = [k \in Nat |-> IF k = 0 THEN zero
                  ELSE IF s[Len(s) - (k - 1)] = more THEN [value |-> g[k - 1].value, read |-> g[k - 1].read + 1]
                  ELSE [value |-> Not(more), read |-> 1]]
<1>1. Loop(s, more) = l[Len(s)]
  BY DEF Loop
<1>2. l = CHOOSE g : g = [k \in Nat |-> IF k = 0 THEN zero ELSE Body(s, more, g[k - 1], k)]
  BY DEF Body, Element
<1> HIDE DEF l
<1>3. NatInductiveDefHypothesis(l, zero, LAMBDA v, k : Body(s, more, v, k))
  BY <1>2 DEF NatInductiveDefHypothesis
<1>4. NatInductiveDefConclusion(l, zero, LAMBDA v, k : Body(s, more, v, k))
  BY <1>3, NatInductiveDef
<1>5. l[0] = zero /\ \A k \in Nat \ {0} : l[k] = Body(s, more, l[k - 1], k)
  BY <1>4 DEF NatInductiveDefConclusion
<1> QED BY <1>1, <1>5

(* What holds for the last k of n elements *)
Suffix(s, more, k, a) ==
  /\ a.value \in BOOLEAN
  /\ (a.value = more) <=> (\A i \in (Len(s) - k + 1)..Len(s) : s[i] = more)
  /\ a.read \in 0..k
  /\ \A i \in (Len(s) - k + 1)..Len(s) : i < Len(s) - k + a.read => s[i] = more
  /\ a.value # more => a.read > 0 /\ s[Len(s) - k + a.read] # more
  /\ a.value = more => a.read = k

THEOREM LoopDecides ==
  ASSUME NEW n \in Nat, NEW s \in [1..n -> BOOLEAN], Len(s) = n, NEW more \in BOOLEAN
  PROVE  Decides(s, more, Loop(s, more))
<1>1. PICK l : /\ Loop(s, more) = l[Len(s)]
               /\ l[0] = [value |-> more, read |-> 0]
               /\ \A k \in Nat \ {0} : l[k] = Body(s, more, l[k - 1], k)
  BY LoopSteps
<1> DEFINE P(k) == k <= n => Suffix(s, more, k, l[k])
<1>2. P(0)
  BY <1>1 DEF Suffix
<1>3. ASSUME NEW k \in Nat, P(k) PROVE P(k + 1)
  <2> SUFFICES ASSUME k + 1 <= n PROVE Suffix(s, more, k + 1, l[k + 1])
    OBVIOUS
  <2> DEFINE a == l[k]  b == l[k + 1]  m == n - k
  <2>1. Suffix(s, more, k, a)
    BY <1>3
  <2>2. b = Body(s, more, a, k + 1)
    BY <1>1, k + 1 \in Nat \ {0}, (k + 1) - 1 = k
  <2>3. m \in 1..n /\ Element(s, k + 1) = s[m] /\ s[m] \in BOOLEAN
    BY DEF Element
  <2>4. (Len(s) - k + 1) = m + 1 /\ (Len(s) - (k + 1) + 1) = m /\ Len(s) - (k + 1) = m - 1 /\ Len(s) - k = m
    OBVIOUS
  <2> HIDE DEF a, b, m
  <2>5. /\ a.value \in BOOLEAN /\ a.read \in 0..k
        /\ (a.value = more) <=> (\A i \in (m + 1)..n : s[i] = more)
        /\ \A i \in (m + 1)..n : i < m + a.read => s[i] = more
        /\ a.value # more => a.read > 0 /\ s[m + a.read] # more
        /\ a.value = more => a.read = k
    BY <2>1, <2>4 DEF Suffix
  <2>6. CASE s[m] = more
    <3>1. b.value = a.value /\ b.read = a.read + 1
      BY <2>2, <2>3, <2>6 DEF Body
    <3>2. \A i \in m..n : i = m \/ i \in (m + 1)..n
      BY <2>3
    <3>3. (b.value = more) <=> (\A i \in m..n : s[i] = more)
      BY <2>3, <2>5, <2>6, <3>1, <3>2
    <3>4. \A i \in m..n : i < m - 1 + b.read => s[i] = more
      BY <2>3, <2>5, <2>6, <3>1, <3>2
    <3>5. m - 1 + b.read = m + a.read
      BY <2>3, <2>5, <3>1
    <3> QED BY <2>3, <2>4, <2>5, <3>1, <3>3, <3>4, <3>5 DEF Suffix, b
  <2>7. CASE s[m] # more
    <3>1. b.value = Not(more) /\ b.read = 1 /\ Not(more) \in BOOLEAN /\ Not(more) # more
      BY <2>2, <2>3, <2>7 DEF Body, Not
    <3>2. m \in m..n /\ m - 1 + b.read = m /\ \A i \in m..n : ~(i < m)
      BY <2>3, <3>1
    <3> QED BY <2>3, <2>4, <2>7, <3>1, <3>2 DEF Suffix, b
  <2> QED BY <2>6, <2>7
<1> HIDE DEF P
<1>4. \A k \in Nat : P(k)
  BY <1>2, <1>3, NatInduction, Isa
<1>5. Suffix(s, more, n, l[n])
  BY <1>4 DEF P
<1>6. n - n + 1 = 1 /\ \A r \in 0..n : n - n + r = r
  OBVIOUS
<1> QED BY <1>1, <1>5, <1>6 DEF Suffix, Decides

(* some is every, seen through Not *)
THEOREM EveryAndSome ==
  ASSUME NEW n \in Nat, NEW s \in [1..n -> BOOLEAN], Len(s) = n,
         NEW t \in [1..n -> BOOLEAN], Len(t) = n, \A i \in 1..n : t[i] = Not(s[i])
  PROVE  Some(s).value = Not(Every(t).value)
  BY LoopDecides, LoopDecides DEF Some, Every, Decides, Not

-----------------------------------------------------------------------------
Made == call \in Calls /\ answer = Answer(call)
Inv == call = NoCall \/ Made

THEOREM Safe == Spec => [](EveryDecides /\ SomeDecides)
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Inv, Made, Next, Answer
<1>3. Inv => EveryDecides /\ SomeDecides
  <2>1. call = NoCall => call.op = "none"
    BY DEF NoCall
  <2>2. ASSUME Made, call.op \in {"every", "some"}
        PROVE  Decides(call.list, call.op = "every", answer)
    <3>1. PICK n \in Lengths : call.list \in [1..n -> BOOLEAN]
      BY <2>2 DEF Made, Calls, Lists, Binary
    <3>2. n \in Nat /\ Len(call.list) = n
      BY <3>1, LengthsNat
    <3>3. answer = Loop(call.list, call.op = "every")
      BY <2>2 DEF Made, Answer, Every, Some
    <3> QED BY <3>1, <3>2, <3>3, LoopDecides
  <2> QED BY <2>1, <2>2 DEF Inv, EveryDecides, SomeDecides
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
=============================================================================
