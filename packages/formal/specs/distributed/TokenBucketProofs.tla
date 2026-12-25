-------------------------- MODULE TokenBucketProofs --------------------------
EXTENDS TokenBucket, TLAPS

LEMMA Distributes == \A a, b \in Int : (a + b) * Refill = a * Refill + b * Refill
  BY Bounds

LEMMA Scales == \A a, b \in Int : a <= b => a * Refill <= b * Refill
  BY Bounds

LEMMA Chain ==
  \A sum, old, before, after, cap, last, new, m, k \in Int :
    /\ sum = old + after
    /\ old + before < cap + (last - m) + Refill
    /\ after <= before + k
    /\ last + k <= new
    => sum < cap + (new - m) + Refill
  BY Bounds

THEOREM Inductive == Spec => []Inv
<1> USE Bounds
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, Budget
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE DEF Inv, TypeOK
  <2>1. CASE Tick
    BY <2>1 DEF Tick, Budget
  <2>2. CASE Mark
    BY <2>2 DEF Mark, Budget
  <2>3. ASSUME NEW n \in 1..Limit, NEW add \in 0..(now - lastRefill), Request(n, add) PROVE Inv'
    <3> DEFINE filled == IF tokens + add >= Limit THEN Limit ELSE tokens + add
               base == IF filled >= Limit THEN now ELSE lastRefill + add * Refill
               spent == IF filled >= n THEN n ELSE 0
    <3>1. /\ add * Refill \in Int /\ add * Refill <= now - lastRefill
          /\ now - lastRefill < add * Refill + Refill
          /\ add * Refill >= 0
      <4>1. (add + 1) * Refill = add * Refill + Refill
        BY Distributes
      <4>2. 0 * Refill <= add * Refill
        BY Scales
      <4> QED BY <4>1, <4>2, <2>3 DEF Request
    <3>2. /\ lastRefill' = base /\ now' = now /\ mark' = mark
          /\ tokens' = filled - spent /\ granted' = granted + spent
      BY <2>3 DEF Request
    <3>3. filled \in 0..Limit /\ spent \in 0..Limit /\ spent <= filled /\ base \in lastRefill..now
      BY <3>1
    <3>4. TypeOK'
      BY <3>2, <3>3
    <3>5. base + Refill > now
      BY <3>1
    <3>6. (granted' + tokens') * Refill = granted * Refill + filled * Refill
      BY <3>2, <3>3, Distributes
    <3>7. filled * Refill <= Limit * Refill /\ filled * Refill \in Int /\ Limit * Refill \in Int
      BY <3>3, Scales
    <3>8. ASSUME granted = 0 PROVE Budget'
      BY <3>2, <3>3, <3>5, <3>6, <3>7, <3>8 DEF Budget
    <3>9. ASSUME granted # 0 PROVE Budget'
      <4>1. granted * Refill + tokens * Refill < Limit * Refill + (lastRefill - mark) + Refill
        BY <3>9, Distributes DEF Budget
      <4>2. filled * Refill <= tokens * Refill + add * Refill
        BY <3>3, Distributes, Scales
      <4>3. granted * Refill \in Int /\ tokens * Refill \in Int
        OBVIOUS
      <4>4. lastRefill + add * Refill <= base
        BY <3>1
      <4>5. /\ (granted' + tokens') * Refill \in Int
            /\ base \in Int /\ lastRefill \in Int /\ mark \in Int
        BY <3>3, <3>6, <3>7, <4>3
      <4>6. (granted' + tokens') * Refill < Limit * Refill + (base - mark) + Refill
        BY <3>1, <3>6, <3>7, <4>1, <4>2, <4>3, <4>4, <4>5, Chain
      <4> QED BY <3>2, <4>6 DEF Budget
    <3> QED BY <3>4, <3>8, <3>9
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, Budget
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Safety == Spec => []NeverExceeds
<1>1. Inv => NeverExceeds
  <2> SUFFICES ASSUME Inv PROVE NeverExceeds
    OBVIOUS
  <2> USE Bounds DEF Inv, TypeOK
  <2>1. granted * Refill <= (granted + tokens) * Refill
    BY Scales
  <2>2. granted * Refill \in Int /\ (granted + tokens) * Refill \in Int /\ Limit * Refill \in Int
    OBVIOUS
  <2>3. 0 * Refill = 0 /\ 0 * Refill <= Limit * Refill
    BY Scales
  <2> QED BY <2>1, <2>2, <2>3 DEF Budget, NeverExceeds
<1> QED BY <1>1, Inductive, PTL
===============================================================================
