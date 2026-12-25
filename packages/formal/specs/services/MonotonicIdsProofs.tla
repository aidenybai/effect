------------------------- MODULE MonotonicIdsProofs --------------------------
EXTENDS MonotonicIds, TLAPS

THEOREM Safety == Spec => []TypeOK
<1> USE Limits DEF TypeOK
<1>1. Init => TypeOK
  BY DEF Init
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF Next, Generate, vars
<1> QED BY <1>1, <1>2, PTL DEF Spec

(* A later time counts more than any count. *)
LEMMA Carry == ASSUME NEW t \in Int, NEW u \in Int, u > t, NEW c \in 0..MaxCount, NEW d \in 0..MaxCount
               PROVE u * (MaxCount + 1) + d > t * (MaxCount + 1) + c
<1> USE Limits
<1> DEFINE size == MaxCount + 1
<1>1. size \in Nat /\ size > 0 /\ c < size /\ d >= 0
  OBVIOUS
<1>2. u - t >= 1 /\ u - t \in Int
  OBVIOUS
<1>3. u * size = t * size + (u - t) * size
  BY <1>1
<1>4. (u - t) * size >= size
  BY <1>1, <1>2
<1>5. u * size \in Int /\ t * size \in Int /\ (u - t) * size \in Int
  BY <1>1
<1> HIDE DEF size
<1>6. u * size + d > t * size + c
  BY <1>1, <1>3, <1>4, <1>5
<1> QED BY <1>6 DEF size

THEOREM Sorted == Spec => Increasing
<1>1. TypeOK /\ [Next]_vars => [Number' > Number]_vars
  <2> SUFFICES ASSUME TypeOK, NEW now \in 0..MaxTime, NEW seed \in Seeds, Generate(now, seed) PROVE Number' > Number
    BY DEF Next
  <2> USE Limits DEF TypeOK
  <2>1. TypeOK'
    BY DEF Generate
  <2>2. CASE time' > time
    BY <2>1, <2>2, Carry DEF Number
  <2>3. CASE time' = time /\ count' = count + 1
    BY <2>3 DEF Number
  <2> QED BY <2>2, <2>3 DEF Generate
<1> QED BY <1>1, Safety, PTL DEF Spec, Increasing

THEOREM Clocks == Spec => InTime
<1>1. TypeOK /\ [Next]_vars => [\A now \in 0..MaxTime, seed \in Seeds: Generate(now, seed) => time' >= now]_vars
  BY Limits DEF TypeOK, Generate
<1> QED BY <1>1, Safety, PTL DEF Spec, InTime
=============================================================================
