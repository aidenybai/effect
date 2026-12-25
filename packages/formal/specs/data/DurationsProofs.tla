-------------------------- MODULE DurationsProofs --------------------------
EXTENDS Durations, DivisionProofs

LEMMA Tags ==
  /\ \A n : Millis(n).tag = "Millis" /\ Millis(n).amount = n
  /\ \A n \in Int \ {0} : Nanos(n).tag = "Nanos" /\ Nanos(n).amount = n
  /\ Nanos(0) = Millis(0)
  /\ Infinity.tag = "Infinity" /\ NegativeInfinity.tag = "NegativeInfinity"
  BY DEF Millis, Nanos, Infinity, NegativeInfinity

LEMMA NanosOf ==
  /\ \A n \in Int : ToNanos(Millis(n)) = n * 1000000 /\ ToNanos(Nanos(n)) = n
  /\ \A n \in Int : IsFinite(Millis(n)) /\ IsFinite(Nanos(n))
<1>1. ASSUME NEW n \in Int PROVE ToNanos(Millis(n)) = n * 1000000 /\ ToNanos(Nanos(n)) = n
  <2>1. ToNanos(Millis(n)) = n * 1000000
    BY Tags DEF ToNanos
  <2>2. CASE n = 0
    BY <2>1, <2>2, Tags
  <2>3. CASE n # 0
    BY <2>3, Tags DEF ToNanos
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1 DEF IsFinite

(* A finite duration is a number of milliseconds, or of nanoseconds other than 0 *)
LEMMA FiniteCases ==
  ASSUME NEW x, IsFinite(x)
  PROVE  /\ x \notin Infinite /\ x.amount \in Int /\ ToNanos(x) \in Int
         /\ \/ x.tag = "Millis" /\ x = Millis(x.amount) /\ ToNanos(x) = x.amount * 1000000
            \/ x.tag = "Nanos" /\ x = Nanos(x.amount) /\ x.amount # 0 /\ ToNanos(x) = x.amount
<1>1. PICK n \in Int : x = Millis(n) \/ x = Nanos(n)
  BY DEF IsFinite
<1>2. CASE x = Millis(n)
  BY <1>1, <1>2, Tags, NanosOf DEF Infinite
<1>3. CASE x = Nanos(n) /\ n # 0
  BY <1>1, <1>3, Tags, NanosOf DEF Infinite
<1>4. CASE x = Nanos(n) /\ n = 0
  BY <1>1, <1>2, <1>4, Tags
<1> QED BY <1>1, <1>2, <1>3, <1>4

LEMMA InfiniteFacts ==
  /\ Infinity # NegativeInfinity /\ Infinite = {Infinity, NegativeInfinity}
  /\ \A x : IsFinite(x) => x # Infinity /\ x # NegativeInfinity
  /\ Infinity \in Infinite /\ NegativeInfinity \in Infinite
<1>1. \A x : IsFinite(x) => x \notin Infinite
  BY FiniteCases
<1> QED BY <1>1, Tags DEF Infinite

LEMMA DurationCases ==
  ASSUME NEW x, IsDuration(x)
  PROVE  \/ IsFinite(x) /\ x \notin Infinite /\ x # Infinity /\ x # NegativeInfinity
         \/ x = Infinity
         \/ x = NegativeInfinity
  BY InfiniteFacts DEF IsDuration

-----------------------------------------------------------------------------
(* Finite durations add like their nanoseconds *)

THEOREM SumExact ==
  ASSUME NEW x, IsFinite(x), NEW y, IsFinite(y)
  PROVE  /\ IsFinite(Sum(x, y)) /\ ToNanos(Sum(x, y)) = ToNanos(x) + ToNanos(y)
         /\ IsFinite(Subtract(x, y)) /\ ToNanos(Subtract(x, y)) = ToNanos(x) - ToNanos(y)
<1>1. x \notin Infinite /\ y \notin Infinite /\ x.amount \in Int /\ y.amount \in Int /\ ToNanos(x) \in Int /\ ToNanos(y) \in Int
  BY FiniteCases
<1>2. CASE BothMillis(x, y)
  <2>1. Sum(x, y) = Millis(x.amount + y.amount) /\ Subtract(x, y) = Millis(x.amount - y.amount)
    BY <1>1, <1>2 DEF Sum, Subtract
  <2>2. ToNanos(x) = x.amount * 1000000 /\ ToNanos(y) = y.amount * 1000000
    BY <1>2 DEF BothMillis, ToNanos
  <2> QED BY <1>1, <2>1, <2>2, NanosOf
<1>3. CASE ~BothMillis(x, y)
  <2>1. Sum(x, y) = Nanos(ToNanos(x) + ToNanos(y)) /\ Subtract(x, y) = Nanos(ToNanos(x) - ToNanos(y))
    BY <1>1, <1>3 DEF Sum, Subtract
  <2> QED BY <1>1, <2>1, NanosOf
<1> QED BY <1>2, <1>3

THEOREM EquivalentIsSameNanos ==
  ASSUME NEW x, IsFinite(x), NEW y, IsFinite(y)
  PROVE  /\ Equivalent(x, y) <=> ToNanos(x) = ToNanos(y)
         /\ Order(x, y) = Cmp(ToNanos(x), ToNanos(y))
<1>1. x \notin Infinite /\ y \notin Infinite /\ x.amount \in Int /\ y.amount \in Int
  BY FiniteCases
<1>2. CASE BothMillis(x, y)
  <2>1. ToNanos(x) = x.amount * 1000000 /\ ToNanos(y) = y.amount * 1000000
    BY <1>2 DEF BothMillis, ToNanos
  <2>2. (Equivalent(x, y) <=> x.amount = y.amount) /\ Order(x, y) = Cmp(x.amount, y.amount)
    BY <1>1, <1>2 DEF Equivalent, Order
  <2> QED BY <1>1, <2>1, <2>2 DEF Cmp
<1>3. CASE ~BothMillis(x, y)
  BY <1>1, <1>3 DEF Equivalent, Order
<1> QED BY <1>2, <1>3

(* The infinities are the ends of the order.  The rank of a duration is -1, 0 or 1. *)
Rank(x) == IF x = Infinity THEN 1 ELSE IF x = NegativeInfinity THEN -1 ELSE 0

LEMMA OrderByRank ==
  ASSUME NEW x, IsDuration(x), NEW y, IsDuration(y)
  PROVE  /\ Order(x, y) = IF Rank(x) = 0 /\ Rank(y) = 0 THEN Cmp(ToNanos(x), ToNanos(y)) ELSE Cmp(Rank(x), Rank(y))
         /\ Rank(x) \in {-1, 0, 1} /\ (Rank(x) = 0 <=> IsFinite(x)) /\ (Rank(x) = 0 => ToNanos(x) \in Int)
         /\ Rank(y) \in {-1, 0, 1} /\ (Rank(y) = 0 <=> IsFinite(y)) /\ (Rank(y) = 0 => ToNanos(y) \in Int)
<1>1. \A z : IsDuration(z) =>
        /\ Rank(z) \in {-1, 0, 1} /\ (Rank(z) = 0 <=> IsFinite(z)) /\ (Rank(z) = 0 => ToNanos(z) \in Int)
        /\ (Rank(z) = 0 <=> z \notin Infinite) /\ (Rank(z) = 1 <=> z = Infinity) /\ (Rank(z) = -1 <=> z = NegativeInfinity)
  <2> SUFFICES ASSUME NEW z, IsDuration(z)
      PROVE /\ Rank(z) \in {-1, 0, 1} /\ (Rank(z) = 0 <=> IsFinite(z)) /\ (Rank(z) = 0 => ToNanos(z) \in Int)
            /\ (Rank(z) = 0 <=> z \notin Infinite) /\ (Rank(z) = 1 <=> z = Infinity) /\ (Rank(z) = -1 <=> z = NegativeInfinity)
    OBVIOUS
  <2>1. CASE IsFinite(z)
    BY <2>1, FiniteCases, InfiniteFacts DEF Rank
  <2>2. CASE z = Infinity
    BY <2>2, InfiniteFacts DEF Rank
  <2>3. CASE z = NegativeInfinity
    BY <2>3, InfiniteFacts DEF Rank
  <2> QED BY <2>1, <2>2, <2>3, DurationCases
<1>2. CASE Rank(x) = 0 /\ Rank(y) = 0
  BY <1>1, <1>2, EquivalentIsSameNanos
<1>3. CASE ~(Rank(x) = 0 /\ Rank(y) = 0)
  <2>1. x \in Infinite \/ y \in Infinite
    BY <1>1, <1>3
  <2>2. /\ (Rank(x) = 0 => x.tag \in {"Millis", "Nanos"}) /\ (Rank(y) = 0 => y.tag \in {"Millis", "Nanos"})
    BY <1>1, FiniteCases
  <2>3. Order(x, y) = Cmp(Rank(x), Rank(y))
    <3>1. CASE Rank(x) = 1
      BY <1>1, <2>1, <2>2, <3>1, Tags, InfiniteFacts DEF Order, Cmp
    <3>2. CASE Rank(x) = -1
      BY <1>1, <2>1, <2>2, <3>2, Tags, InfiniteFacts DEF Order, Cmp
    <3>3. CASE Rank(x) = 0
      BY <1>1, <2>1, <2>2, <3>3, Tags, InfiniteFacts DEF Order, Cmp
    <3> QED BY <1>1, <3>1, <3>2, <3>3
  <2> QED BY <1>1, <1>3, <2>3
<1> QED BY <1>1, <1>2, <1>3

THEOREM OrderIsTotal ==
  ASSUME NEW x, IsDuration(x), NEW y, IsDuration(y), NEW z, IsDuration(z)
  PROVE  /\ Order(x, y) \in {-1, 0, 1} /\ Order(x, y) = -Order(y, x)
         /\ Order(x, y) = 0 <=> Equivalent(x, y)
         /\ Order(x, y) <= 0 /\ Order(y, z) <= 0 => Order(x, z) <= 0
<1>1. Order(x, y) \in {-1, 0, 1} /\ Order(x, y) = -Order(y, x)
  BY OrderByRank DEF Cmp
<1>2. Order(x, y) = 0 <=> Equivalent(x, y)
  <2>1. CASE IsFinite(x) /\ IsFinite(y)
    BY <2>1, EquivalentIsSameNanos, FiniteCases DEF Cmp
  <2>2. CASE x \in Infinite \/ y \in Infinite
    <3>1. Order(x, y) = 0 <=> x.tag = y.tag
      BY <2>2 DEF Order
    <3> QED BY <2>2, <3>1 DEF Equivalent
  <2> QED BY <2>1, <2>2 DEF IsDuration
<1>3. ASSUME Order(x, y) <= 0, Order(y, z) <= 0 PROVE Order(x, z) <= 0
  BY <1>3, OrderByRank DEF Cmp
<1> QED BY <1>1, <1>2, <1>3

THEOREM NegateReverses ==
  ASSUME NEW x, IsDuration(x), NEW y, IsDuration(y)
  PROVE  /\ IsDuration(Negate(x)) /\ Negate(Negate(x)) = x
         /\ Order(Negate(x), Negate(y)) = Order(y, x)
         /\ (IsFinite(x) => IsFinite(Negate(x)) /\ ToNanos(Negate(x)) = -ToNanos(x))
         /\ Equivalent(Subtract(x, y), Sum(x, Negate(y)))
<1>1. ASSUME NEW z, IsFinite(z) PROVE IsFinite(Negate(z)) /\ ToNanos(Negate(z)) = -ToNanos(z) /\ Negate(Negate(z)) = z
  <2>1. z # Infinity /\ z # NegativeInfinity /\ z.amount \in Int
    BY <1>1, FiniteCases, InfiniteFacts
  <2>2. CASE z.tag = "Millis"
    <3>1. Negate(z) = Millis(-z.amount) /\ z = Millis(z.amount) /\ ToNanos(z) = z.amount * 1000000
      BY <1>1, <2>1, <2>2, FiniteCases DEF Negate
    <3>2. Negate(Millis(-z.amount)) = Millis(z.amount)
      <4>1. IsFinite(Millis(-z.amount)) /\ Millis(-z.amount).tag = "Millis" /\ Millis(-z.amount).amount = -z.amount
        BY <2>1, NanosOf, Tags
      <4>2. -(-z.amount) = z.amount
        BY <2>1
      <4> QED BY <4>1, <4>2, InfiniteFacts DEF Negate
    <3> QED BY <2>1, <3>1, <3>2, NanosOf
  <2>3. CASE z.tag = "Nanos"
    <3>1. Negate(z) = Nanos(-z.amount) /\ z = Nanos(z.amount) /\ ToNanos(z) = z.amount /\ z.amount # 0
      BY <1>1, <2>1, <2>3, FiniteCases, "Nanos" # "Millis" DEF Negate
    <3>2. Negate(Nanos(-z.amount)) = Nanos(z.amount)
      <4>1. IsFinite(Nanos(-z.amount)) /\ Nanos(-z.amount).tag = "Nanos" /\ Nanos(-z.amount).amount = -z.amount
        BY <2>1, <3>1, NanosOf, Tags, -z.amount \in Int \ {0}
      <4>2. -(-z.amount) = z.amount
        BY <2>1
      <4> QED BY <4>1, <4>2, InfiniteFacts, "Nanos" # "Millis" DEF Negate
    <3> QED BY <2>1, <3>1, <3>2, NanosOf
  <2> QED BY <1>1, <2>2, <2>3, FiniteCases
<1>2. Negate(Infinity) = NegativeInfinity /\ Negate(NegativeInfinity) = Infinity
  BY InfiniteFacts DEF Negate
<1>3. ASSUME NEW z, IsDuration(z)
      PROVE  IsDuration(Negate(z)) /\ Negate(Negate(z)) = z /\ Rank(Negate(z)) = -Rank(z)
  <2>1. CASE IsFinite(z)
    <3>1. Rank(z) = 0 /\ Rank(Negate(z)) = 0
      BY <1>1, <2>1, InfiniteFacts DEF Rank
    <3> QED BY <1>1, <2>1, <3>1 DEF IsDuration
  <2>2. CASE z = Infinity \/ z = NegativeInfinity
    BY <1>2, <2>2, InfiniteFacts DEF Rank, IsDuration
  <2> QED BY <1>3, <2>1, <2>2, DurationCases
<1>4. Order(Negate(x), Negate(y)) = Order(y, x)
  <2>1. CASE IsFinite(x) /\ IsFinite(y)
    <3>1. ToNanos(x) \in Int /\ ToNanos(y) \in Int
      BY <2>1, FiniteCases
    <3> QED BY <1>1, <2>1, <3>1, EquivalentIsSameNanos DEF Cmp
  <2>2. CASE ~(IsFinite(x) /\ IsFinite(y))
    <3>1. Order(y, x) = Cmp(Rank(y), Rank(x)) /\ Rank(x) \in {-1, 0, 1} /\ Rank(y) \in {-1, 0, 1} /\ ~(Rank(x) = 0 /\ Rank(y) = 0)
      BY <2>2, OrderByRank
    <3>2. Order(Negate(x), Negate(y)) = Cmp(-Rank(x), -Rank(y))
      BY <1>3, <3>1, OrderByRank
    <3> QED BY <3>1, <3>2 DEF Cmp
  <2> QED BY <2>1, <2>2
<1>5. Equivalent(Subtract(x, y), Sum(x, Negate(y)))
  <2>1. CASE IsFinite(x) /\ IsFinite(y)
    <3>1. /\ IsFinite(Subtract(x, y)) /\ ToNanos(Subtract(x, y)) = ToNanos(x) - ToNanos(y)
          /\ IsFinite(Sum(x, Negate(y))) /\ ToNanos(Sum(x, Negate(y))) = ToNanos(x) + (-ToNanos(y))
      BY <1>1, <2>1, SumExact
    <3>2. ToNanos(x) \in Int /\ ToNanos(y) \in Int
      BY <2>1, FiniteCases
    <3> QED BY <3>1, <3>2, EquivalentIsSameNanos
  <2>2. CASE ~(IsFinite(x) /\ IsFinite(y))
    <3>1. Subtract(x, y) = Sum(x, Negate(y))
      <4>1. CASE IsFinite(x)
        <5>1. (y = Infinity \/ y = NegativeInfinity) /\ x # Infinity /\ x # NegativeInfinity /\ x \notin Infinite
          BY <2>2, <4>1, DurationCases, InfiniteFacts, FiniteCases
        <5> QED BY <1>2, <5>1, InfiniteFacts DEF Subtract, Sum
      <4>2. CASE x = Infinity
        <5>1. CASE IsFinite(y)
          BY <1>1, <4>2, <5>1, InfiniteFacts DEF Subtract, Sum
        <5>2. CASE y = Infinity \/ y = NegativeInfinity
          BY <1>2, <4>2, <5>2, InfiniteFacts DEF Subtract, Sum
        <5> QED BY <5>1, <5>2, DurationCases
      <4>3. CASE x = NegativeInfinity
        <5>1. CASE IsFinite(y)
          BY <1>1, <4>3, <5>1, InfiniteFacts DEF Subtract, Sum
        <5>2. CASE y = Infinity \/ y = NegativeInfinity
          BY <1>2, <4>3, <5>2, InfiniteFacts DEF Subtract, Sum
        <5> QED BY <5>1, <5>2, DurationCases
      <4> QED BY <4>1, <4>2, <4>3, DurationCases
    <3>2. \A z : Equivalent(z, z)
      BY DEF Equivalent
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>3, <1>4, <1>5

(* The finite durations are an ordered commutative group.  With both infinities *)
(* the sum isn't associative: (oo + -oo) + 1 = 1, and oo + (-oo + 1) = 0.       *)
THEOREM SumIsGroup ==
  ASSUME NEW x, IsFinite(x), NEW y, IsFinite(y), NEW z, IsFinite(z)
  PROVE  /\ Equivalent(Sum(Sum(x, y), z), Sum(x, Sum(y, z)))
         /\ Equivalent(Sum(x, y), Sum(y, x))
         /\ Equivalent(Sum(x, Zero), x) /\ Equivalent(Sum(Zero, x), x)
         /\ Equivalent(Sum(x, Negate(x)), Zero)
         /\ Order(Sum(x, z), Sum(y, z)) = Order(x, y)
<1>1. ToNanos(x) \in Int /\ ToNanos(y) \in Int /\ ToNanos(z) \in Int
  BY FiniteCases
<1>2. IsFinite(Zero) /\ ToNanos(Zero) = 0
  BY NanosOf DEF Zero
<1>3. IsFinite(Negate(x)) /\ ToNanos(Negate(x)) = -ToNanos(x)
  BY NegateReverses DEF IsDuration
<1>4. Equivalent(Sum(Sum(x, y), z), Sum(x, Sum(y, z)))
  <2>1. IsFinite(Sum(x, y)) /\ IsFinite(Sum(y, z)) /\ ToNanos(Sum(x, y)) = ToNanos(x) + ToNanos(y) /\ ToNanos(Sum(y, z)) = ToNanos(y) + ToNanos(z)
    BY SumExact
  <2>2. /\ IsFinite(Sum(Sum(x, y), z)) /\ ToNanos(Sum(Sum(x, y), z)) = (ToNanos(x) + ToNanos(y)) + ToNanos(z)
        /\ IsFinite(Sum(x, Sum(y, z))) /\ ToNanos(Sum(x, Sum(y, z))) = ToNanos(x) + (ToNanos(y) + ToNanos(z))
    BY <2>1, SumExact
  <2> QED BY <1>1, <2>2, EquivalentIsSameNanos
<1>5. Equivalent(Sum(x, y), Sum(y, x))
  <2>1. /\ IsFinite(Sum(x, y)) /\ ToNanos(Sum(x, y)) = ToNanos(x) + ToNanos(y)
        /\ IsFinite(Sum(y, x)) /\ ToNanos(Sum(y, x)) = ToNanos(y) + ToNanos(x)
    BY SumExact
  <2> QED BY <1>1, <2>1, EquivalentIsSameNanos
<1>6. Equivalent(Sum(x, Zero), x) /\ Equivalent(Sum(Zero, x), x)
  <2>1. /\ IsFinite(Sum(x, Zero)) /\ ToNanos(Sum(x, Zero)) = ToNanos(x) + 0
        /\ IsFinite(Sum(Zero, x)) /\ ToNanos(Sum(Zero, x)) = 0 + ToNanos(x)
    BY <1>2, SumExact
  <2> QED BY <1>1, <2>1, EquivalentIsSameNanos
<1>7. Equivalent(Sum(x, Negate(x)), Zero)
  <2>1. IsFinite(Sum(x, Negate(x))) /\ ToNanos(Sum(x, Negate(x))) = ToNanos(x) + (-ToNanos(x))
    BY <1>3, SumExact
  <2> QED BY <1>1, <1>2, <2>1, EquivalentIsSameNanos
<1>8. Order(Sum(x, z), Sum(y, z)) = Order(x, y)
  <2>1. /\ IsFinite(Sum(x, z)) /\ ToNanos(Sum(x, z)) = ToNanos(x) + ToNanos(z)
        /\ IsFinite(Sum(y, z)) /\ ToNanos(Sum(y, z)) = ToNanos(y) + ToNanos(z)
    BY SumExact
  <2> QED BY <1>1, <2>1, EquivalentIsSameNanos DEF Cmp
<1> QED BY <1>4, <1>5, <1>6, <1>7, <1>8

THEOREM TimesExact ==
  ASSUME NEW x, IsFinite(x), NEW k \in Int
  PROVE  IsFinite(Times(x, k)) /\ ToNanos(Times(x, k)) = ToNanos(x) * k
<1>1. x \notin Infinite /\ x.amount \in Int /\ x.amount * k \in Int
  BY FiniteCases
<1>2. (x.amount * k) * 1000000 = (x.amount * 1000000) * k
  <2>1. \A i, j \in Int : (i * j) * 1000000 = (i * 1000000) * j
    OBVIOUS
  <2> QED BY <1>1, <2>1
<1>3. CASE x.tag = "Millis"
  BY <1>1, <1>2, <1>3, NanosOf DEF Times, ToNanos
<1>4. CASE x.tag # "Millis"
  BY <1>1, <1>4, NanosOf DEF Times, ToNanos
<1> QED BY <1>3, <1>4

-----------------------------------------------------------------------------

THEOREM RoundsAway ==
  ASSUME NEW n \in Int, NEW d \in Nat, d > 0
  PROVE  IsNearestAway(n, d, DivideAway(n, d)) /\ DivideAway(n, d) \in Int
<1> DEFINE a == Abs(n)
           q == a \div d
           s == a % d
           r == q + (IF s * 2 >= d THEN 1 ELSE 0)
<1>1. a \in Nat /\ (n < 0 => n = -a) /\ (~(n < 0) => n = a)
  BY DEF Abs
<1> HIDE DEF a
<1>2. q \in Int /\ q >= 0 /\ s \in 0..(d - 1)
  BY <1>1
<1>3. a = q * d + s
  <2>1. \A i \in Nat : i = (i \div d) * d + (i % d)
    OBVIOUS
  <2> QED BY <1>1, <2>1
<1>4. DivideAway(n, d) = IF n < 0 THEN -r ELSE r
  BY DEF DivideAway, a
<1> HIDE DEF q, s
<1> DEFINE p == q * d
<1>5. p \in Int /\ p >= 0 /\ a = p + s
  <2>1. \A i, j \in Nat : i * j \in Nat
    OBVIOUS
  <2> QED BY <1>2, <1>3, <2>1
<1>6. r \in Int /\ r * d = IF s * 2 >= d THEN p + d ELSE p
  <2>1. (q + 1) * d = q * d + d /\ (q + 0) * d = q * d
    BY <1>2
  <2> QED BY <1>2, <2>1
<1>7. (-r) * d = -(r * d)
  BY <1>6
<1> DEFINE w == r * d
<1> HIDE DEF p, r
<1>8. w \in Int /\ w >= 0 /\ 2 * (a - w) < d /\ 2 * (w - a) <= d /\ (2 * (w - a) = d => w > a)
  BY <1>2, <1>5, <1>6
<1> HIDE DEF w
<1>9. CASE n < 0
  <2>1. DivideAway(n, d) * d = -w
    BY <1>4, <1>7, <1>9 DEF w
  <2>2. n - (-w) = w - a /\ -w - n = a - w /\ Abs(-w) = w /\ Abs(n) = a
    BY <1>1, <1>8, <1>9 DEF Abs, a
  <2> QED BY <1>1, <1>4, <1>6, <1>8, <1>9, <2>1, <2>2 DEF IsNearestAway
<1>10. CASE ~(n < 0)
  <2>1. DivideAway(n, d) * d = w
    BY <1>4, <1>10 DEF w
  <2>2. Abs(w) = w /\ Abs(n) = a /\ n = a
    BY <1>1, <1>8, <1>10 DEF Abs, a
  <2> QED BY <1>1, <1>4, <1>6, <1>8, <1>10, <2>1, <2>2 DEF IsNearestAway
<1> QED BY <1>9, <1>10

-----------------------------------------------------------------------------
(* The parts of a duration are in their ranges, and give it back *)

THEOREM PartsExact ==
  ASSUME NEW n \in Int
  PROVE  LET p == Parts(n) IN
         /\ p.days \in Nat /\ p.hours \in 0..23 /\ p.minutes \in 0..59 /\ p.seconds \in 0..59
         /\ p.millis \in 0..999 /\ p.nanos \in 0..999999
         /\ Abs(n) = (((((p.days * 24) + p.hours) * 60 + p.minutes) * 60 + p.seconds) * 1000 + p.millis) * 1000000 + p.nanos
<1> DEFINE a == Abs(n)  ms == a \div 1000000  sec == ms \div 1000  min == sec \div 60  hr == min \div 60
<1>1. a \in Nat
  BY DEF Abs
<1> HIDE DEF a
<1>2. ms \in Nat /\ a % 1000000 \in 0..999999 /\ a = ms * 1000000 + (a % 1000000)
  BY <1>1
<1> HIDE DEF ms
<1>3. sec \in Nat /\ ms % 1000 \in 0..999 /\ ms = sec * 1000 + (ms % 1000)
  BY <1>2
<1> HIDE DEF sec
<1>4. min \in Nat /\ sec % 60 \in 0..59 /\ sec = min * 60 + (sec % 60)
  BY <1>3
<1> HIDE DEF min
<1>5. hr \in Nat /\ min % 60 \in 0..59 /\ min = hr * 60 + (min % 60)
  BY <1>4
<1> HIDE DEF hr
<1>6. hr \div 24 \in Nat /\ hr % 24 \in 0..23 /\ hr = (hr \div 24) * 24 + (hr % 24)
  BY <1>5
<1>7. Parts(n) = [days |-> hr \div 24, hours |-> hr % 24, minutes |-> min % 60, seconds |-> sec % 60,
                  millis |-> ms % 1000, nanos |-> a % 1000000]
  BY DEF Parts, a, ms, sec, min, hr
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF a

THEOREM IsoRoundTrip ==
  ASSUME NEW n \in Int
  PROVE  /\ IsoTotal(IsoParts(n)) = Abs(n)
         /\ IsoParts(n).days \in Nat /\ IsoParts(n).hours \in 0..23 /\ IsoParts(n).minutes \in 0..59
         /\ IsoParts(n).seconds \in 0..59 /\ IsoParts(n).fraction \in 0..999999999
<1> DEFINE a == Abs(n)
           D == 86400 * Nano  H == 3600 * Nano  M == 60 * Nano
           d == a \div D  h == (a % D) \div H  m == (a % H) \div M  s == (a % M) \div Nano  f == a % Nano
<1>1. a \in Nat
  BY DEF Abs
<1>2. /\ D \in Nat /\ D > 0 /\ H \in Nat /\ H > 0 /\ M \in Nat /\ M > 0 /\ Nano \in Nat /\ Nano > 0
      /\ D = 24 * H /\ H = 60 * M /\ M = 60 * Nano /\ Nano = 1000000000
  BY DEF Nano
<1>3. IsoParts(n) = [days |-> d, hours |-> h, minutes |-> m, seconds |-> s, fraction |-> f]
  BY DEF IsoParts
<1>4. IsoTotal(IsoParts(n)) = d * D + h * H + m * M + s * Nano + f
  BY <1>3 DEF IsoTotal
<1> HIDE DEF a, D, H, M
<1>5. d \in Nat /\ a = d * D + (a % D) /\ a % D \in Int
  BY <1>1, <1>2, DivMod
<1>6. h \in 0..23 /\ a % D = h * H + (a % H) /\ a % H \in Int
  BY <1>1, <1>2, Nested, 24 \in Nat, 24 > 0
<1>7. m \in 0..59 /\ a % H = m * M + (a % M) /\ a % M \in Int
  BY <1>1, <1>2, Nested, 60 \in Nat, 60 > 0
<1>8. s \in 0..59 /\ a % M = s * Nano + f /\ f \in 0..(Nano - 1)
  BY <1>1, <1>2, Nested, 60 \in Nat, 60 > 0
<1> HIDE DEF d, h, m, s, f
<1>9. a = d * D + h * H + m * M + s * Nano + f
  <2> DEFINE A == d * D  B == h * H  C == m * M  E == s * Nano
  <2>1. A \in Int /\ B \in Int /\ C \in Int /\ E \in Int
    BY <1>2, <1>5, <1>6, <1>7, <1>8
  <2>2. a = A + (a % D) /\ a % D = B + (a % H) /\ a % H = C + (a % M) /\ a % M = E + f
    BY <1>5, <1>6, <1>7, <1>8
  <2> HIDE DEF A, B, C, E
  <2>3. a = A + B + C + E + f
    BY <1>2, <1>5, <1>6, <1>7, <1>8, <2>1, <2>2
  <2> QED BY <2>3 DEF A, B, C, E
<1>10. f \in 0..999999999
  BY <1>2, <1>8
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF a

THEOREM HrTimeExact ==
  ASSUME NEW n \in Int
  PROVE  /\ n = HrTime(n).seconds * Nano + HrTime(n).nanos
         /\ Abs(HrTime(n).nanos) < Nano /\ HrTime(n).seconds \in Int /\ HrTime(n).nanos \in Int
<1> DEFINE a == Abs(n)  q == a \div 1000000000  r == a % 1000000000
<1>1. a \in Nat /\ n = IF n < 0 THEN -a ELSE a
  BY DEF Abs
<1> HIDE DEF a
<1>2. q \in Nat /\ r \in 0..999999999 /\ a = q * 1000000000 + r
  BY <1>1
<1>3. HrTime(n) = [seconds |-> (IF n < 0 THEN -1 ELSE 1) * q, nanos |-> (IF n < 0 THEN -1 ELSE 1) * r]
  BY DEF HrTime, Nano, a
<1> HIDE DEF q, r
<1>4. CASE n < 0
  BY <1>1, <1>2, <1>3, <1>4 DEF Abs, Nano
<1>5. CASE ~(n < 0)
  BY <1>1, <1>2, <1>3, <1>5 DEF Abs, Nano
<1> QED BY <1>4, <1>5

-----------------------------------------------------------------------------

THEOREM Safe == Spec => [](SumIsExact /\ SubtractIsExact /\ OrderIsEquality /\ TimesRounds)
<1> DEFINE Made == call \in Calls /\ answer = Answer(call)
           Inv == call = NoCall \/ Made
           Good == SumIsExact /\ SubtractIsExact /\ OrderIsEquality /\ TimesRounds
<1>1. /\ \A n \in Signed(Amounts) : n \in Int
      /\ \A n \in Signed({m \in Amounts : m < 1000}) : n \in Int
      /\ \A n \in Signed(Divisors) : n \in Int
  BY ConstantsNat DEF Signed
<1>2. \A x \in Finite : IsFinite(x)
  BY <1>1 DEF Finite, IsFinite
<1>3. \A x \in Operands : IsDuration(x)
  BY <1>2 DEF Operands, IsDuration
<1>4. Made => Good
  <2> SUFFICES ASSUME Made PROVE Good
    OBVIOUS
  <2>1. CASE call.op = "sum"
    <3>1. IsDuration(call.self) /\ IsDuration(call.that) /\ answer = [duration |-> Sum(call.self, call.that)]
      BY <1>3, <2>1 DEF Calls, Answer
    <3> QED BY <2>1, <3>1, SumExact DEF SumIsExact, SubtractIsExact, OrderIsEquality, TimesRounds, IsDuration
  <2>2. CASE call.op = "subtract"
    <3>1. IsDuration(call.self) /\ IsDuration(call.that) /\ answer = [duration |-> Subtract(call.self, call.that)]
      BY <1>3, <2>2 DEF Calls, Answer
    <3> QED BY <2>2, <3>1, SumExact DEF SumIsExact, SubtractIsExact, OrderIsEquality, TimesRounds, IsDuration
  <2>3. CASE call.op = "order"
    <3>1. IsDuration(call.self) /\ IsDuration(call.that) /\ answer = [order |-> Order(call.self, call.that)]
      BY <1>3, <2>3 DEF Calls, Answer
    <3> QED BY <2>3, <3>1, OrderIsTotal DEF SumIsExact, SubtractIsExact, OrderIsEquality, TimesRounds
  <2>4. CASE call.op = "eighths"
    <3>1. IsFinite(call.self) /\ call.factor \in Int /\ answer = [nanos |-> DivideAway(ToNanos(call.self) * call.factor, 8)]
      BY <1>1, <1>2, <2>4 DEF Calls, Answer
    <3>2. ToNanos(call.self) * call.factor \in Int
      BY <3>1, FiniteCases
    <3>3. IsNearestAway(ToNanos(call.self) * call.factor, 8, answer.nanos)
      BY <3>1, <3>2, RoundsAway, 8 \in Nat, 8 > 0
    <3> QED BY <2>4, <3>3 DEF SumIsExact, SubtractIsExact, OrderIsEquality, TimesRounds
  <2>5. CASE call.op \notin {"sum", "subtract", "order", "eighths"}
    BY <2>5 DEF SumIsExact, SubtractIsExact, OrderIsEquality, TimesRounds
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5
<1>5. Inv => Good
  BY <1>4 DEF NoCall, SumIsExact, SubtractIsExact, OrderIsEquality, TimesRounds
<1>6. Init => Inv
  BY DEF Init
<1>7. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Next
<1> QED BY <1>5, <1>6, <1>7, PTL DEF Spec
=============================================================================
