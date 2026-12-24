---------------------------- MODULE OrdersProofs ----------------------------
EXTENDS Orders, NaturalsInduction, TLAPS

(* Strict steps win over equal ones *)
LEMMA Chain ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW y \in A, NEW z \in A
  PROVE  /\ O[x][y] \in Ordering /\ O[x][y] = -O[y][x]
         /\ O[x][y] <= 0 /\ O[y][z] <= 0 => O[x][z] <= 0
         /\ O[x][y] <= 0 /\ O[y][z] < 0 => O[x][z] < 0
         /\ O[x][y] < 0 /\ O[y][z] <= 0 => O[x][z] < 0
         /\ O[x][y] = 0 /\ O[y][z] = 0 => O[x][z] = 0
<1>1. /\ O[x][y] \in Ordering /\ O[y][x] \in Ordering /\ O[y][z] \in Ordering
      /\ O[z][y] \in Ordering /\ O[x][z] \in Ordering /\ O[z][x] \in Ordering
  BY DEF IsOrder
<1>2. O[x][y] = -O[y][x] /\ O[y][z] = -O[z][y] /\ O[x][z] = -O[z][x]
  BY DEF IsOrder
<1>3. /\ O[x][y] <= 0 /\ O[y][z] <= 0 => O[x][z] <= 0
      /\ O[z][y] <= 0 /\ O[y][x] <= 0 => O[z][x] <= 0
      /\ O[z][x] <= 0 /\ O[x][y] <= 0 => O[z][y] <= 0
      /\ O[y][z] <= 0 /\ O[z][x] <= 0 => O[y][x] <= 0
  BY DEF IsOrder
<1> QED BY <1>1, <1>2, <1>3 DEF Ordering

THEOREM AlwaysEqualIsOrder == ASSUME NEW A PROVE IsOrder(A, AlwaysEqual(A))
  BY DEF IsOrder, AlwaysEqual, Ordering

THEOREM FlipIsOrder ==
  ASSUME NEW A, NEW O, IsOrder(A, O) PROVE IsOrder(A, Flip(A, O))
<1>1. \A x, y \in A : Flip(A, O)[x][y] = O[y][x]
  BY DEF Flip, IsOrder
<1>2. Flip(A, O) \in [A -> [A -> Ordering]]
  BY DEF Flip, IsOrder, Ordering
<1> QED BY <1>1, <1>2, Chain DEF IsOrder

THEOREM FlipTwice ==
  ASSUME NEW A, NEW O, IsOrder(A, O) PROVE Flip(A, Flip(A, O)) = O
<1>1. \A x, y \in A : Flip(A, Flip(A, O))[x][y] = O[x][y]
  BY DEF Flip, IsOrder
<1> QED BY <1>1 DEF Flip, IsOrder

THEOREM CombineIsOrder ==
  ASSUME NEW A, NEW O, NEW P, IsOrder(A, O), IsOrder(A, P) PROVE IsOrder(A, Combine(A, O, P))
<1> DEFINE C == Combine(A, O, P)
<1>1. \A x, y \in A : C[x][y] = First(O[x][y], P[x][y])
  BY DEF Combine, First, IsOrder
<1>2. C \in [A -> [A -> Ordering]]
  BY DEF Combine, First, IsOrder, Ordering
<1> HIDE DEF C
<1>3. ASSUME NEW x \in A, NEW y \in A PROVE C[x][x] = 0 /\ C[x][y] = -C[y][x]
  <2>1. O[x][x] = 0 /\ P[x][x] = 0
    BY DEF IsOrder
  <2>2. /\ O[x][y] \in Ordering /\ O[y][x] \in Ordering /\ O[x][y] = -O[y][x]
        /\ P[x][y] \in Ordering /\ P[y][x] \in Ordering /\ P[x][y] = -P[y][x]
    BY Chain
  <2> QED BY <1>1, <2>1, <2>2 DEF First, Ordering
<1>4. ASSUME NEW x \in A, NEW y \in A, NEW z \in A, C[x][y] <= 0, C[y][z] <= 0
      PROVE  C[x][z] <= 0
  <2>1. /\ First(O[x][y], P[x][y]) <= 0 /\ First(O[y][z], P[y][z]) <= 0
        /\ C[x][z] = First(O[x][z], P[x][z])
    BY <1>1, <1>4
  <2>2. /\ O[x][y] \in Ordering /\ O[y][z] \in Ordering /\ O[x][z] \in Ordering
        /\ P[x][y] \in Ordering /\ P[y][z] \in Ordering /\ P[x][z] \in Ordering
    BY Chain
  <2>3. /\ O[x][y] <= 0 /\ O[y][z] < 0 => O[x][z] < 0
        /\ O[x][y] < 0 /\ O[y][z] <= 0 => O[x][z] < 0
        /\ O[x][y] = 0 /\ O[y][z] = 0 => O[x][z] = 0
        /\ P[x][y] <= 0 /\ P[y][z] <= 0 => P[x][z] <= 0
    BY Chain
  <2> QED BY <2>1, <2>2, <2>3 DEF First, Ordering
<1> QED BY <1>2, <1>3, <1>4 DEF IsOrder, C

THEOREM CombineIsMonoid ==
  ASSUME NEW A, NEW O, NEW P, NEW Q, IsOrder(A, O), IsOrder(A, P), IsOrder(A, Q)
  PROVE  /\ Combine(A, Combine(A, O, P), Q) = Combine(A, O, Combine(A, P, Q))
         /\ Combine(A, AlwaysEqual(A), O) = O
         /\ Combine(A, O, AlwaysEqual(A)) = O
<1>1. ASSUME NEW x \in A, NEW y \in A
      PROVE  /\ Combine(A, Combine(A, O, P), Q)[x][y] = Combine(A, O, Combine(A, P, Q))[x][y]
             /\ Combine(A, AlwaysEqual(A), O)[x][y] = O[x][y]
             /\ Combine(A, O, AlwaysEqual(A))[x][y] = O[x][y]
  BY DEF Combine, AlwaysEqual, First, IsOrder
<1> QED BY <1>1 DEF Combine, AlwaysEqual, IsOrder

(* Order.combine of two orders decides like the first one wherever it can *)
THEOREM CombineRefines ==
  ASSUME NEW A, NEW O, NEW P, IsOrder(A, O), NEW x \in A, NEW y \in A, O[x][y] # 0
  PROVE  Combine(A, O, P)[x][y] = O[x][y]
  BY DEF Combine, First, IsOrder

THEOREM MapInputIsOrder ==
  ASSUME NEW A, NEW B, NEW O, IsOrder(A, O), NEW f \in [B -> A] PROVE IsOrder(B, MapInput(B, O, f))
<1>1. \A x, y \in B : MapInput(B, O, f)[x][y] = O[f[x]][f[y]]
  BY DEF MapInput, IsOrder
<1>2. MapInput(B, O, f) \in [B -> [B -> Ordering]]
  BY DEF MapInput, IsOrder, Ordering
<1> QED BY <1>1, <1>2 DEF IsOrder

-----------------------------------------------------------------------------
(* min and max are the greatest lower and the least upper bound *)

THEOREM MinIsMeet ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW y \in A, NEW z \in A
  PROVE  /\ Min(O, x, y) \in {x, y}
         /\ O[Min(O, x, y)][x] <= 0 /\ O[Min(O, x, y)][y] <= 0
         /\ O[z][x] <= 0 /\ O[z][y] <= 0 => O[z][Min(O, x, y)] <= 0
<1>1. O[x][x] = 0 /\ O[y][y] = 0 /\ O[x][y] \in Ordering /\ O[y][x] \in Ordering /\ O[x][y] = -O[y][x]
  BY DEF IsOrder
<1> QED BY <1>1 DEF Min, Ordering

THEOREM MaxIsJoin ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW y \in A, NEW z \in A
  PROVE  /\ Max(O, x, y) \in {x, y}
         /\ O[x][Max(O, x, y)] <= 0 /\ O[y][Max(O, x, y)] <= 0
         /\ O[x][z] <= 0 /\ O[y][z] <= 0 => O[Max(O, x, y)][z] <= 0
<1>1. O[x][x] = 0 /\ O[y][y] = 0 /\ O[x][y] \in Ordering /\ O[y][x] \in Ordering /\ O[x][y] = -O[y][x]
  BY DEF IsOrder
<1> QED BY <1>1 DEF Max, Ordering

(* Equal values are kept from the left, so these hold exactly and not up to the order *)
THEOREM MinIsAssociative ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW y \in A, NEW z \in A
  PROVE  Min(O, Min(O, x, y), z) = Min(O, x, Min(O, y, z)) /\ Min(O, x, x) = x
<1>1. /\ O[x][y] <= 0 /\ O[y][z] <= 0 => O[x][z] <= 0
      /\ O[y][x] < 0 /\ O[z][y] < 0 => O[z][x] < 0
      /\ O[x][y] <= 0 /\ O[z][y] < 0 => O[x][z] \in Ordering
  BY Chain
<1>2. /\ O[x][y] \in Ordering /\ O[y][z] \in Ordering /\ O[x][z] \in Ordering
      /\ O[y][x] = -O[x][y] /\ O[z][y] = -O[y][z] /\ O[z][x] = -O[x][z]
  BY Chain
<1>3. O[x][x] = 0 /\ O[y][y] = 0 /\ O[z][z] = 0
  BY DEF IsOrder
<1> QED BY <1>1, <1>2, <1>3 DEF Min, Ordering

THEOREM MaxIsAssociative ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW y \in A, NEW z \in A
  PROVE  Max(O, Max(O, x, y), z) = Max(O, x, Max(O, y, z)) /\ Max(O, x, x) = x
<1>1. /\ O[z][y] <= 0 /\ O[y][x] <= 0 => O[z][x] <= 0
      /\ O[x][y] < 0 /\ O[y][z] < 0 => O[x][z] < 0
  BY Chain
<1>2. /\ O[x][y] \in Ordering /\ O[y][z] \in Ordering /\ O[x][z] \in Ordering
      /\ O[y][x] = -O[x][y] /\ O[z][y] = -O[y][z] /\ O[z][x] = -O[x][z]
  BY Chain
<1>3. O[x][x] = 0 /\ O[y][y] = 0 /\ O[z][z] = 0
  BY DEF IsOrder
<1> QED BY <1>1, <1>2, <1>3 DEF Max, Ordering

THEOREM Absorption ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW y \in A
  PROVE  Min(O, x, Max(O, x, y)) = x /\ Max(O, x, Min(O, x, y)) = x
<1>1. O[x][x] = 0 /\ O[x][y] \in Ordering
  BY DEF IsOrder
<1> QED BY <1>1 DEF Min, Max, Ordering

THEOREM ClampIsBetween ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW x \in A, NEW low \in A, NEW high \in A, O[low][high] <= 0
  PROVE  /\ Clamp(O, x, low, high) \in {x, low, high}
         /\ IsBetween(O, Clamp(O, x, low, high), low, high)
         /\ IsBetween(O, x, low, high) => Clamp(O, x, low, high) = x
         /\ Clamp(O, Clamp(O, x, low, high), low, high) = Clamp(O, x, low, high)
<1>1. /\ O[x][x] = 0 /\ O[low][low] = 0 /\ O[high][high] = 0
      /\ O[x][low] \in Ordering /\ O[low][x] = -O[x][low]
      /\ O[x][high] \in Ordering /\ O[high][x] = -O[x][high]
      /\ O[low][high] \in Ordering /\ O[high][low] = -O[low][high]
  BY DEF IsOrder
<1>2. \A y \in A : IsBetween(O, y, low, high) => Clamp(O, y, low, high) = y
  <2> TAKE y \in A
  <2>1. O[y][low] \in Ordering /\ O[y][high] \in Ordering
    BY DEF IsOrder
  <2> QED BY <2>1 DEF IsBetween, Clamp, Min, Max, Ordering
<1>3. Clamp(O, x, low, high) \in {x, low, high} /\ IsBetween(O, Clamp(O, x, low, high), low, high)
  BY <1>1 DEF IsBetween, Clamp, Min, Max, Ordering
<1> QED BY <1>2, <1>3

-----------------------------------------------------------------------------
(* Arrays are ordered by their first difference, and then by their lengths *)

(* What decides at index i, where a missing element comes before any other *)
Cell(O, a, b, i) ==
  IF i <= Len(a) /\ i <= Len(b) THEN O[a[i]][b[i]]
  ELSE IF i <= Len(a) THEN 1
  ELSE IF i <= Len(b) THEN -1
  ELSE 0

Decides(O, a, b, i) ==
  i \in Nat \ {0} /\ Cell(O, a, b, i) # 0 /\ \A j \in 1..(i - 1) : Cell(O, a, b, j) = 0

LEMMA CellIsOrder ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW i \in Nat \ {0},
         NEW a \in Seq(A), NEW b \in Seq(A), NEW c \in Seq(A)
  PROVE  /\ Cell(O, a, b, i) \in Ordering /\ Cell(O, a, a, i) = 0
         /\ Cell(O, a, b, i) = -Cell(O, b, a, i)
         /\ Cell(O, a, b, i) <= 0 /\ Cell(O, b, c, i) < 0 => Cell(O, a, c, i) < 0
         /\ Cell(O, a, b, i) < 0 /\ Cell(O, b, c, i) <= 0 => Cell(O, a, c, i) < 0
         /\ Cell(O, a, b, i) = 0 /\ Cell(O, b, c, i) = 0 => Cell(O, a, c, i) = 0
<1>1. /\ i <= Len(a) => a[i] \in A
      /\ i <= Len(b) => b[i] \in A
      /\ i <= Len(c) => c[i] \in A
      /\ Len(a) \in Nat /\ Len(b) \in Nat /\ Len(c) \in Nat
  OBVIOUS
<1>2. \A x \in A : O[x][x] = 0
  BY DEF IsOrder
<1>3. \A x, y, z \in A :
         /\ O[x][y] \in Ordering /\ O[x][y] = -O[y][x]
         /\ O[x][y] <= 0 /\ O[y][z] < 0 => O[x][z] < 0
         /\ O[x][y] < 0 /\ O[y][z] <= 0 => O[x][z] < 0
         /\ O[x][y] = 0 /\ O[y][z] = 0 => O[x][z] = 0
  BY Chain
<1>4. Cell(O, a, b, i) \in Ordering /\ Cell(O, a, a, i) = 0
  BY <1>1, <1>2, <1>3 DEF Cell, Ordering
<1>5. Cell(O, a, b, i) = -Cell(O, b, a, i)
  BY <1>1, <1>3 DEF Cell, Ordering
<1>6. CASE i <= Len(a) /\ i <= Len(b) /\ i <= Len(c)
  BY <1>1, <1>3, <1>4, <1>5, <1>6 DEF Cell
<1>7. CASE ~(i <= Len(a) /\ i <= Len(b) /\ i <= Len(c))
  BY <1>1, <1>3, <1>4, <1>5, <1>7 DEF Cell, Ordering
<1> QED BY <1>4, <1>5, <1>6, <1>7

LEMMA LeastDecides ==
  ASSUME NEW O, NEW a, NEW b, NEW n \in Nat \ {0}, Cell(O, a, b, n) # 0
  PROVE  \E i \in 1..n : Decides(O, a, b, i)
<1> DEFINE Q(m) == m > 0 /\ Cell(O, a, b, m) # 0 => \E i \in 1..m : Decides(O, a, b, i)
<1>1. ASSUME NEW m \in Nat, \A k \in 0..(m - 1) : Q(k) PROVE Q(m)
  <2>1. CASE \E j \in 1..(m - 1) : Cell(O, a, b, j) # 0
    BY <1>1, <2>1
  <2>2. CASE \A j \in 1..(m - 1) : Cell(O, a, b, j) = 0
    BY <2>2 DEF Decides
  <2> QED BY <2>1, <2>2
<1>2. \A m \in Nat : Q(m)
  <2> HIDE DEF Q
  <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

LEMMA ArrayOrderIsFirstCell ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW a \in Seq(A), NEW b \in Seq(A)
  PROVE  /\ \A i : Decides(O, a, b, i) => ArrayOrder(O, a, b) = Cell(O, a, b, i)
         /\ (\A i \in Nat \ {0} : Cell(O, a, b, i) = 0) => ArrayOrder(O, a, b) = 0
         /\ ArrayOrder(O, a, b) # 0 => \E i \in Nat \ {0} : Decides(O, a, b, i)
<1>1. Len(a) \in Nat /\ Len(b) \in Nat
  OBVIOUS
<1>2. \A i \in Nat \ {0} : i <= Len(a) /\ i <= Len(b) => (IsFirstDifference(O, a, b, i) <=> Decides(O, a, b, i))
  BY <1>1 DEF IsFirstDifference, Decides, Cell
<1>3. ASSUME NEW i, Decides(O, a, b, i) PROVE ArrayOrder(O, a, b) = Cell(O, a, b, i)
  <2>1. \A k : Decides(O, a, b, k) => k = i
    <3> SUFFICES ASSUME NEW k, Decides(O, a, b, k) PROVE k = i
      OBVIOUS
    <3>1. ~(k < i) /\ ~(i < k)
      BY <1>3 DEF Decides
    <3> QED BY <3>1, <1>3 DEF Decides
  <2>2. CASE i <= Len(a) /\ i <= Len(b)
    <3>1. i \in 1..Len(a) /\ IsFirstDifference(O, a, b, i)
      BY <1>1, <1>2, <1>3, <2>2 DEF Decides
    <3>2. \A k \in 1..Len(a) : IsFirstDifference(O, a, b, k) => k = i
      BY <1>1, <1>2, <2>1 DEF IsFirstDifference
    <3>3. (CHOOSE k \in 1..Len(a) : IsFirstDifference(O, a, b, k)) = i
      BY <3>1, <3>2
    <3> QED BY <3>1, <3>3, <2>2 DEF ArrayOrder, Cell
  <2>3. CASE ~(i <= Len(a) /\ i <= Len(b))
    <3>1. ~ \E k \in 1..Len(a) : IsFirstDifference(O, a, b, k)
      BY <1>1, <1>2, <2>1, <2>3 DEF IsFirstDifference
    <3>2. ArrayOrder(O, a, b) = Sign(Len(a) - Len(b))
      BY <3>1 DEF ArrayOrder
    <3>3. (i <= Len(a) /\ i > Len(b)) \/ (i > Len(a) /\ i <= Len(b))
      BY <1>1, <1>3, <2>3 DEF Decides, Cell
    <3> QED BY <1>1, <1>3, <3>2, <3>3 DEF Decides, Cell, Sign
  <2> QED BY <2>2, <2>3
<1>4. ASSUME \A i \in Nat \ {0} : Cell(O, a, b, i) = 0 PROVE ArrayOrder(O, a, b) = 0
  <2>1. ~ \E k \in 1..Len(a) : IsFirstDifference(O, a, b, k)
    BY <1>1, <1>2, <1>4 DEF Decides, IsFirstDifference
  <2>2. Len(a) = Len(b)
    <3>1. CASE Len(a) < Len(b)
      BY <1>1, <1>4, <3>1 DEF Cell
    <3>2. CASE Len(b) < Len(a)
      BY <1>1, <1>4, <3>2 DEF Cell
    <3> QED BY <1>1, <3>1, <3>2
  <2> QED BY <1>1, <2>1, <2>2 DEF ArrayOrder, Sign
<1>5. ASSUME ArrayOrder(O, a, b) # 0 PROVE \E i \in Nat \ {0} : Decides(O, a, b, i)
  <2>1. PICK n \in Nat \ {0} : Cell(O, a, b, n) # 0
    BY <1>4, <1>5
  <2> QED BY <2>1, LeastDecides
<1> QED BY <1>3, <1>4, <1>5

THEOREM ArrayOrderIsOrder ==
  ASSUME NEW A, NEW O, IsOrder(A, O), NEW a \in Seq(A), NEW b \in Seq(A), NEW c \in Seq(A)
  PROVE  /\ ArrayOrder(O, a, a) = 0
         /\ ArrayOrder(O, a, b) = -ArrayOrder(O, b, a)
         /\ ArrayOrder(O, a, b) <= 0 /\ ArrayOrder(O, b, c) <= 0 => ArrayOrder(O, a, c) <= 0
<1>1. ArrayOrder(O, a, a) = 0
  BY CellIsOrder, ArrayOrderIsFirstCell
<1>2. ArrayOrder(O, a, b) = -ArrayOrder(O, b, a)
  <2>1. \A i \in Nat \ {0} : Cell(O, a, b, i) = -Cell(O, b, a, i) /\ Cell(O, a, b, i) \in Ordering
    BY CellIsOrder
  <2>2. \A i \in Nat \ {0} : Cell(O, b, a, i) \in Ordering
    BY CellIsOrder
  <2>3. CASE \E i \in Nat \ {0} : Decides(O, a, b, i)
    <3>1. PICK i \in Nat \ {0} : Decides(O, a, b, i)
      BY <2>3
    <3>2. Decides(O, b, a, i)
      BY <3>1, <2>1, <2>2 DEF Decides, Ordering
    <3>3. ArrayOrder(O, a, b) = Cell(O, a, b, i) /\ ArrayOrder(O, b, a) = Cell(O, b, a, i)
      BY <3>1, <3>2, ArrayOrderIsFirstCell
    <3> QED BY <3>3, <2>1
  <2>4. CASE ~ \E i \in Nat \ {0} : Decides(O, a, b, i)
    <3>1. \A i \in Nat \ {0} : Cell(O, a, b, i) = 0
      BY <2>4, LeastDecides
    <3>2. \A i \in Nat \ {0} : Cell(O, b, a, i) = 0
      BY <3>1, <2>1, <2>2 DEF Ordering
    <3>3. ArrayOrder(O, a, b) = 0 /\ ArrayOrder(O, b, a) = 0
      BY <3>1, <3>2, ArrayOrderIsFirstCell
    <3> QED BY <3>3
  <2> QED BY <2>3, <2>4
<1>3. ASSUME ArrayOrder(O, a, b) <= 0, ArrayOrder(O, b, c) <= 0 PROVE ArrayOrder(O, a, c) <= 0
  <2>1. \A i \in Nat \ {0} :
           /\ Cell(O, a, b, i) \in Ordering
           /\ Cell(O, a, b, i) <= 0 /\ Cell(O, b, c, i) < 0 => Cell(O, a, c, i) < 0
           /\ Cell(O, a, b, i) < 0 /\ Cell(O, b, c, i) <= 0 => Cell(O, a, c, i) < 0
           /\ Cell(O, a, b, i) = 0 /\ Cell(O, b, c, i) = 0 => Cell(O, a, c, i) = 0
    BY CellIsOrder
  <2>2. \A i \in Nat \ {0} : Cell(O, b, c, i) \in Ordering /\ Cell(O, a, c, i) \in Ordering
    BY CellIsOrder
  <2>3. \A i : Decides(O, a, b, i) => Cell(O, a, b, i) <= 0
    BY <1>3, ArrayOrderIsFirstCell
  <2>4. \A i : Decides(O, b, c, i) => Cell(O, b, c, i) <= 0
    BY <1>3, ArrayOrderIsFirstCell
  <2>5. CASE \E i \in Nat \ {0} : Decides(O, a, b, i) \/ Decides(O, b, c, i)
    <3>1. PICK i \in Nat \ {0} : /\ Cell(O, a, b, i) # 0 \/ Cell(O, b, c, i) # 0
                                /\ \A j \in 1..(i - 1) : Cell(O, a, b, j) = 0 /\ Cell(O, b, c, j) = 0
      <4>1. CASE \E i \in Nat \ {0} : Decides(O, a, b, i)
        <5>1. PICK i \in Nat \ {0} : Decides(O, a, b, i)
          BY <4>1
        <5>2. CASE \A j \in 1..(i - 1) : Cell(O, b, c, j) = 0
          BY <5>1, <5>2 DEF Decides
        <5>3. CASE \E j \in 1..(i - 1) : Cell(O, b, c, j) # 0
          <6>1. PICK j \in 1..(i - 1) : Cell(O, b, c, j) # 0
            BY <5>3
          <6>2. PICK k \in 1..j : Decides(O, b, c, k)
            BY <6>1, LeastDecides
          <6>3. k \in Nat \ {0} /\ k < i
            BY <6>1, <6>2
          <6> QED BY <5>1, <6>2, <6>3 DEF Decides
        <5> QED BY <5>2, <5>3
      <4>2. CASE ~ \E i \in Nat \ {0} : Decides(O, a, b, i)
        <5>1. \A i \in Nat \ {0} : Cell(O, a, b, i) = 0
          BY <4>2, LeastDecides
        <5>2. PICK i \in Nat \ {0} : Decides(O, b, c, i)
          BY <2>5, <4>2
        <5> QED BY <5>1, <5>2 DEF Decides
      <4> QED BY <4>1, <4>2
    <3>2. Cell(O, a, b, i) <= 0
      BY <3>1, <2>1, <2>3 DEF Decides, Ordering
    <3>3. Cell(O, b, c, i) <= 0
      BY <3>1, <2>2, <2>4 DEF Decides, Ordering
    <3>4. Cell(O, a, c, i) < 0
      BY <3>1, <3>2, <3>3, <2>1, <2>2 DEF Ordering
    <3>5. \A j \in 1..(i - 1) : Cell(O, a, c, j) = 0
      BY <3>1, <2>1
    <3>6. Decides(O, a, c, i)
      BY <3>4, <3>5 DEF Decides
    <3> QED BY <3>4, <3>6, ArrayOrderIsFirstCell
  <2>6. CASE ~ \E i \in Nat \ {0} : Decides(O, a, b, i) \/ Decides(O, b, c, i)
    <3>1. \A i \in Nat \ {0} : Cell(O, a, b, i) = 0 /\ Cell(O, b, c, i) = 0
      BY <2>6, LeastDecides
    <3>2. \A i \in Nat \ {0} : Cell(O, a, c, i) = 0
      BY <3>1, <2>1
    <3>3. ArrayOrder(O, a, c) = 0
      BY <3>2, ArrayOrderIsFirstCell
    <3> QED BY <3>3
  <2> QED BY <2>5, <2>6
<1> QED BY <1>1, <1>2, <1>3

-----------------------------------------------------------------------------

THEOREM AlwaysTrueIsEquivalence == ASSUME NEW A PROVE IsEquivalence(A, AlwaysTrue(A))
  BY DEF IsEquivalence, AlwaysTrue

THEOREM BothIsEquivalence ==
  ASSUME NEW A, NEW E, NEW F, IsEquivalence(A, E), IsEquivalence(A, F) PROVE IsEquivalence(A, Both(A, E, F))
<1>1. \A x, y \in A : Both(A, E, F)[x][y] = (E[x][y] /\ F[x][y])
  BY DEF Both, IsEquivalence
<1>2. Both(A, E, F) \in [A -> [A -> BOOLEAN]]
  BY DEF Both
<1> QED BY <1>1, <1>2 DEF IsEquivalence

THEOREM MapEquivalenceIsEquivalence ==
  ASSUME NEW A, NEW B, NEW E, IsEquivalence(A, E), NEW f \in [B -> A]
  PROVE  IsEquivalence(B, MapEquivalence(B, E, f))
<1>1. \A x, y \in B : MapEquivalence(B, E, f)[x][y] = E[f[x]][f[y]]
  BY DEF MapEquivalence, IsEquivalence
<1>2. MapEquivalence(B, E, f) \in [B -> [B -> BOOLEAN]]
  BY DEF MapEquivalence
<1> QED BY <1>1, <1>2 DEF IsEquivalence

THEOREM OrderGivesEquivalence ==
  ASSUME NEW A, NEW O, IsOrder(A, O) PROVE IsEquivalence(A, FromOrder(A, O))
<1>1. \A x, y \in A : FromOrder(A, O)[x][y] = (O[x][y] = 0)
  BY DEF FromOrder
<1>2. FromOrder(A, O) \in [A -> [A -> BOOLEAN]]
  BY DEF FromOrder
<1>3. \A x \in A : O[x][x] = 0
  BY DEF IsOrder
<1>4. \A x, y \in A : O[x][y] = 0 => O[y][x] = 0
  BY DEF IsOrder, Ordering
<1> QED BY <1>1, <1>2, <1>3, <1>4, Chain DEF IsEquivalence

THEOREM ArrayEquivalenceIsEquivalence ==
  ASSUME NEW A, NEW E, IsEquivalence(A, E), NEW a \in Seq(A), NEW b \in Seq(A), NEW c \in Seq(A)
  PROVE  /\ ArrayEquivalence(E, a, a)
         /\ ArrayEquivalence(E, a, b) => ArrayEquivalence(E, b, a)
         /\ ArrayEquivalence(E, a, b) /\ ArrayEquivalence(E, b, c) => ArrayEquivalence(E, a, c)
<1>1. /\ \A i \in 1..Len(a) : a[i] \in A
      /\ \A i \in 1..Len(b) : b[i] \in A
      /\ \A i \in 1..Len(c) : c[i] \in A
  OBVIOUS
<1> QED BY <1>1 DEF ArrayEquivalence, IsEquivalence

-----------------------------------------------------------------------------
(* A reducer can split its input anywhere *)

THEOREM OrderingIsMonoid == IsMonoid(Ordering, First, 0)
  BY DEF IsMonoid, First, Ordering

THEOREM FoldAppends ==
  ASSUME NEW A, NEW op(_, _), NEW e, IsMonoid(A, op, e), NEW s \in Seq(A), NEW t \in Seq(A),
         NEW f, NEW g, NEW h, IsFold(A, op, e, s, f), IsFold(A, op, e, t, g), IsFold(A, op, e, s \o t, h)
  PROVE  h[Len(s \o t)] = op(f[Len(s)], g[Len(t)])
<1>1. /\ Len(s) \in Nat /\ Len(t) \in Nat /\ Len(s \o t) = Len(s) + Len(t)
      /\ \A i \in 1..Len(s) : (s \o t)[i] = s[i] /\ s[i] \in A
      /\ \A i \in 1..Len(t) : (s \o t)[Len(s) + i] = t[i] /\ t[i] \in A
  OBVIOUS
<1> DEFINE P(i) == i <= Len(s) => h[i] = f[i]
           Q(i) == i <= Len(t) => h[Len(s) + i] = op(f[Len(s)], g[i])
<1>2. \A i \in Nat : P(i)
  <2>1. P(0)
    BY DEF IsFold
  <2>2. ASSUME NEW i \in Nat, P(i) PROVE P(i + 1)
    <3> SUFFICES ASSUME i + 1 <= Len(s) PROVE h[i + 1] = f[i + 1]
      OBVIOUS
    <3>1. i + 1 \in 1..Len(s) /\ i + 1 \in 1..Len(s \o t) /\ (i + 1) - 1 = i
      BY <1>1
    <3>2. h[i + 1] = op(h[i], (s \o t)[i + 1]) /\ f[i + 1] = op(f[i], s[i + 1])
      BY <3>1 DEF IsFold
    <3> QED BY <3>1, <3>2, <2>2, <1>1
  <2> QED BY <2>1, <2>2, NatInduction, Isa
<1>3. h[Len(s)] = f[Len(s)] /\ f[Len(s)] \in A
  BY <1>1, <1>2 DEF IsFold
<1>4. \A i \in Nat : Q(i)
  <2>1. Q(0)
    BY <1>1, <1>3 DEF IsFold, IsMonoid
  <2>2. ASSUME NEW i \in Nat, Q(i) PROVE Q(i + 1)
    <3> SUFFICES ASSUME i + 1 <= Len(t) PROVE h[Len(s) + (i + 1)] = op(f[Len(s)], g[i + 1])
      OBVIOUS
    <3>1. /\ i + 1 \in 1..Len(t) /\ Len(s) + (i + 1) \in 1..Len(s \o t) /\ (i + 1) - 1 = i
          /\ (Len(s) + (i + 1)) - 1 = Len(s) + i /\ i \in 0..Len(t)
      BY <1>1
    <3>2. h[Len(s) + (i + 1)] = op(h[Len(s) + i], (s \o t)[Len(s) + (i + 1)])
      BY <3>1 DEF IsFold
    <3>3. g[i + 1] = op(g[i], t[i + 1]) /\ g[i] \in A
      BY <3>1 DEF IsFold
    <3>4. (s \o t)[Len(s) + (i + 1)] = t[i + 1] /\ t[i + 1] \in A
      BY <3>1, <1>1
    <3>5. h[Len(s) + i] = op(f[Len(s)], g[i])
      BY <2>2, <3>1, <1>1
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <1>3 DEF IsMonoid
  <2> QED BY <2>1, <2>2, NatInduction, Isa
<1> QED BY <1>1, <1>4

-----------------------------------------------------------------------------

LEMMA RankedIsOrder ==
  ASSUME NEW r \in [S -> Ranks]
  PROVE  IsOrder(S, Ranked(r)) /\ IsEquivalence(S, SameRank(r))
<1>1. \A x \in S : r[x] \in Int
  BY RanksInt
<1>2. /\ \A x, y \in S : Ranked(r)[x][y] = Sign(r[x] - r[y])
      /\ \A x, y \in S : SameRank(r)[x][y] = (r[x] = r[y])
  BY DEF Ranked, SameRank
<1>3. Ranked(r) \in [S -> [S -> Ordering]] /\ SameRank(r) \in [S -> [S -> BOOLEAN]]
  BY DEF Ranked, SameRank, Sign, Ordering
<1>4. IsOrder(S, Ranked(r))
  <2>1. \A x, y \in S : Ranked(r)[x][y] <= 0 <=> r[x] <= r[y]
    BY <1>1, <1>2 DEF Sign
  <2>2. \A x, y \in S : Ranked(r)[x][y] = -Ranked(r)[y][x]
    BY <1>1, <1>2 DEF Sign
  <2>3. \A x \in S : Ranked(r)[x][x] = 0
    BY <1>1, <1>2 DEF Sign
  <2>4. \A x, y, z \in S : r[x] <= r[y] /\ r[y] <= r[z] => r[x] <= r[z]
    BY <1>1
  <2> QED BY <1>3, <2>1, <2>2, <2>3, <2>4 DEF IsOrder
<1>5. IsEquivalence(S, SameRank(r))
  BY <1>2, <1>3 DEF IsEquivalence
<1> QED BY <1>4, <1>5

THEOREM AlwaysLawful == Spec => []IsLawful
<1>1. Init => IsLawful
  BY AlwaysEqualIsOrder DEF Init, IsLawful, NoCall, EquivalenceCalls
<1>2. IsLawful /\ [Next]_<<call, answer>> => IsLawful'
  <2> SUFFICES ASSUME IsLawful, [Next]_<<call, answer>> PROVE IsLawful'
    OBVIOUS
  <2>1. CASE UNCHANGED <<call, answer>>
    BY <2>1 DEF IsLawful
  <2>2. ASSUME call' \in OrderCalls, answer' = Answer(call') PROVE IsOrder(S, answer') /\ call' \notin EquivalenceCalls
    <3>1. \A O \in Orders : IsOrder(S, O)
      BY RankedIsOrder DEF Orders
    <3>2. CASE call'.op = "flip"
      BY <2>2, <3>1, <3>2, FlipIsOrder DEF OrderCalls, EquivalenceCalls, Answer
    <3>3. CASE call'.op = "combine"
      BY <2>2, <3>1, <3>3, CombineIsOrder DEF OrderCalls, EquivalenceCalls, Answer
    <3>4. CASE call'.op = "mapInput"
      BY <2>2, <3>1, <3>4, MapInputIsOrder DEF OrderCalls, EquivalenceCalls, Answer
    <3> QED BY <2>2, <3>2, <3>3, <3>4 DEF OrderCalls
  <2>3. ASSUME call' \in EquivalenceCalls, answer' = Answer(call')
        PROVE  IsEquivalence(S, answer') /\ call' \notin {NoCall} \cup OrderCalls
    <3>1. (\A O \in Orders : IsOrder(S, O)) /\ (\A E \in Equivalences : IsEquivalence(S, E))
      BY RankedIsOrder DEF Orders, Equivalences
    <3>2. CASE call'.op = "both"
      BY <2>3, <3>1, <3>2, BothIsEquivalence DEF OrderCalls, EquivalenceCalls, Answer, NoCall
    <3>3. CASE call'.op = "mapEquivalence"
      BY <2>3, <3>1, <3>3, MapEquivalenceIsEquivalence DEF OrderCalls, EquivalenceCalls, Answer, NoCall
    <3>4. CASE call'.op = "fromOrder"
      BY <2>3, <3>1, <3>4, OrderGivesEquivalence DEF OrderCalls, EquivalenceCalls, Answer, NoCall
    <3> QED BY <2>3, <3>2, <3>3, <3>4 DEF EquivalenceCalls
  <2>4. Next => IsLawful'
    BY <2>2, <2>3 DEF Next, IsLawful, NoCall
  <2> QED BY <2>1, <2>4
<1> QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
