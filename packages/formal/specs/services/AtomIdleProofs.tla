--------------------------- MODULE AtomIdleProofs ----------------------------
EXTENDS AtomIdle, TLAPS

LEMMA Remainder ==
  ASSUME NEW n \in Nat
  PROVE  n % Resolution \in 0..Resolution - 1
  BY Types

LEMMA RoundDownRange ==
  ASSUME NEW n \in Nat
  PROVE  /\ RoundDown(n) \in Int
         /\ RoundDown(n) <= n
         /\ n - Resolution < RoundDown(n)
<1>1. PICK r \in 0..Resolution - 1: r = n % Resolution
  BY Remainder
<1>2. RoundDown(n) = n - r
  BY <1>1 DEF RoundDown
<1> QED BY <1>2, Types

LEMMA BucketRange ==
  ASSUME NEW ttl \in Nat, NEW time \in Nat
  PROVE  /\ Bucket(ttl, time) \in Nat
         /\ time + ttl < Bucket(ttl, time)
         /\ Bucket(ttl, time) <= time + ttl + 2 * Resolution
<1> DEFINE up == RoundUp(ttl)
           down == RoundDown(time + up)
<1>1. ttl + Resolution - 1 \in Nat
  BY Types
<1>2. up \in Nat /\ ttl <= up /\ up <= ttl + Resolution - 1
  BY <1>1, RoundDownRange, Types DEF RoundUp
<1>3. down \in Int /\ down <= time + up /\ time + up - Resolution < down
  <2> HIDE DEF up
  <2>1. time + up \in Nat
    BY <1>2
  <2> QED BY <1>2, <2>1, RoundDownRange, Types
<1>4. Bucket(ttl, time) = down + Resolution
  BY DEF Bucket
<1> HIDE DEF up, down
<1> QED BY <1>2, <1>3, <1>4, Types

THEOREM Safety == Spec => []Inv
<1> USE Types DEF Inv, TypeOK, Rounded
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Pass
    BY <2>1 DEF Pass, InTime
  <2>2. ASSUME NEW a \in Atom, Use(a) PROVE Inv'
    BY <2>2 DEF Use
  <2>3. ASSUME NEW a \in Atom, Release(a) PROVE Inv'
    <3>1. /\ Bucket(Ttl[a], now) \in Nat
          /\ now + Ttl[a] < Bucket(Ttl[a], now)
          /\ Bucket(Ttl[a], now) <= now + Ttl[a] + 2 * Resolution
      BY BucketRange
    <3> QED BY <2>3, <3>1 DEF Release
  <2>4. ASSUME NEW a \in Atom, Sweep(a) PROVE Inv'
    BY <2>4 DEF Sweep, InTime
  <2>5. CASE UNCHANGED vars
    BY <2>5 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Lifetime == Spec => KeptLongEnough
<1>1. Inv /\ [Next]_vars =>
        [\A a \in Atom: state[a] = "idle" /\ state'[a] = "absent" =>
           /\ now' > since[a] + Ttl[a]
           /\ now' <= since[a] + Ttl[a] + 2 * Resolution]_vars
  BY Types DEF Inv, TypeOK, Rounded, Next, Pass, Use, Release, Sweep, vars
<1> QED BY <1>1, Safety, PTL DEF Spec, KeptLongEnough
=============================================================================
