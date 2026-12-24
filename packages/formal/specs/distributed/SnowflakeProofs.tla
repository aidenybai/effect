--------------------------- MODULE SnowflakeProofs ---------------------------
EXTENDS Snowflake, TLAPS

LEMMA Scales == \A i, j, size \in Nat : i <= j => i * size <= j * size
  OBVIOUS

THEOREM Inductive == Spec => []Inv
<1> USE Types DEF Inv, TypeOK, Follows
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  BY DEF Next, Generate, vars
<1>3. QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Monotonic == Spec => Increases
<1>1. Inv /\ [Next]_vars => [Before(last, last')]_vars
  BY Types DEF Inv, TypeOK, Follows, Next, Generate, vars, Before
<1> QED BY <1>1, Inductive, PTL DEF Spec, Increases

(* The number of an id keeps the order of the pairs for one machine. *)
THEOREM Ordered ==
  ASSUME NEW s \in Nat, NEW t \in Nat, NEW m \in 0..(Machines - 1),
         NEW a \in 0..(PerMillisecond - 1), NEW b \in 0..(PerMillisecond - 1),
         Before(<<s, a>>, <<t, b>>)
  PROVE  Id(s, m, a) < Id(t, m, b)
<1> USE Types
<1> DEFINE x == s * Machines + m
           y == t * Machines + m
<1>1. x \in Nat /\ y \in Nat
  OBVIOUS
<1>2. CASE s = t /\ a < b
  BY <1>2, <1>1 DEF Id
<1>3. CASE s < t
  <2>1. s * Machines + Machines <= t * Machines
    <3>1. (s + 1) * Machines <= t * Machines
      BY <1>3
    <3> QED BY <3>1
  <2>2. x + 1 <= y
    BY <2>1
  <2>3. (x + 1) * PerMillisecond <= y * PerMillisecond
    BY <2>2, <1>1
  <2>4. (x + 1) * PerMillisecond = x * PerMillisecond + PerMillisecond
    BY <1>1
  <2>5. x * PerMillisecond \in Int /\ y * PerMillisecond \in Int
    BY <1>1
  <2> QED BY <2>3, <2>4, <2>5 DEF Id
<1> QED BY <1>2, <1>3 DEF Before

(* Two machines never make the same id. *)
THEOREM Unique ==
  ASSUME NEW s \in Nat, NEW t \in Nat, NEW m \in 0..(Machines - 1), NEW n \in 0..(Machines - 1),
         NEW a \in 0..(PerMillisecond - 1), NEW b \in 0..(PerMillisecond - 1),
         Id(s, m, a) = Id(t, n, b)
  PROVE  s = t /\ m = n /\ a = b
<1> USE Types
<1>1. ASSUME NEW p \in Nat, NEW q \in Nat, NEW size \in Nat, size >= 1,
             NEW c \in 0..(size - 1), NEW d \in 0..(size - 1), p * size + c = q * size + d
      PROVE  p = q /\ c = d
  <2>1. ASSUME NEW u \in Nat, NEW v \in Nat, u < v PROVE u * size + size <= v * size
    <3>1. (u + 1) * size <= v * size
      BY <2>1, u + 1 \in Nat, u + 1 <= v, Scales
    <3>2. (u + 1) * size = u * size + size
      BY <1>1
    <3> QED BY <3>1, <3>2
  <2>2. p * size \in Int /\ q * size \in Int
    BY <1>1
  <2>3. ~(p < q)
    BY <1>1, <2>1, <2>2
  <2>4. ~(q < p)
    BY <1>1, <2>1, <2>2
  <2> QED BY <1>1, <2>2, <2>3, <2>4
<1>2. s * Machines + m \in Nat /\ t * Machines + n \in Nat
  OBVIOUS
<1>3. s * Machines + m = t * Machines + n /\ a = b
  BY <1>1, <1>2 DEF Id
<1> QED BY <1>1, <1>3
===============================================================================
