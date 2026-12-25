---------------------------- MODULE JwtTimeProofs ----------------------------
EXTENDS JwtTime, TLAPS

LEMMA Second == ASSUME NEW c \in Nat
                PROVE /\ c \div 1000 \in Nat
                      /\ 1000 * (c \div 1000) <= c
                      /\ c < 1000 * (c \div 1000) + 1000
OBVIOUS

(* A whole second has come when its first millisecond has. *)
LEMMA Whole == ASSUME NEW c \in Nat, NEW n \in Nat, 1000 * n <= c, c < 1000 * n + 1000, NEW d \in Int
               PROVE d <= n <=> d * 1000 <= c
OBVIOUS

THEOREM Safety == Spec => []TypeOK
<1>1. Init => TypeOK
  BY Durations DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_vars => TypeOK'
  BY DEF TypeOK, Next, Verify, Tick, vars
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM Window == Spec => []Exact
<1>1. TypeOK => Exact
  <2> SUFFICES ASSUME TypeOK PROVE Exact
    OBVIOUS
  <2>1. now \in Nat /\ 1000 * now <= clock /\ clock < 1000 * now + 1000
    BY Second DEF TypeOK, now
  <2>2. Expired <=> ~(clock < (exp + Tolerance) * 1000)
    <3>1. exp + Tolerance \in Int /\ (Expired <=> exp + Tolerance <= now)
      BY <2>1, Durations DEF TypeOK, Expired
    <3> QED BY <2>1, <3>1, Whole DEF TypeOK
  <2>3. NotYetValid <=> ~((nbf - Tolerance) * 1000 <= clock)
    <3>1. nbf - Tolerance \in Int /\ (NotYetValid <=> ~(nbf - Tolerance <= now))
      BY <2>1, Durations DEF TypeOK, NotYetValid
    <3> QED BY <2>1, <3>1, Whole DEF TypeOK
  <2>4. Future <=> ~((iat - Tolerance) * 1000 <= clock)
    <3>1. iat - Tolerance \in Int /\ (Future <=> ~(iat - Tolerance <= now))
      BY <2>1, Durations DEF TypeOK, Future
    <3> QED BY <2>1, <3>1, Whole DEF TypeOK
  <2>5. TooOld <=> ~(clock < (iat + MaxAge + Tolerance + 1) * 1000)
    <3>1. iat + MaxAge + Tolerance + 1 \in Int /\ (TooOld <=> iat + MaxAge + Tolerance + 1 <= now)
      BY <2>1, Durations DEF TypeOK, TooOld
    <3> QED BY <2>1, <3>1, Whole DEF TypeOK
  <2> QED BY <2>2, <2>3, <2>4, <2>5 DEF Exact, Check, InWindow
<1> QED BY <1>1, Safety, PTL

THEOREM Aging == Spec => StaysOld
<1>1. TypeOK /\ TypeOK' /\ [Next]_vars => [(Check \in {"expired", "tooOld"}) => Check' # "accepted"]_vars
  <2> SUFFICES ASSUME TypeOK, TypeOK', Next, Check \in {"expired", "tooOld"} PROVE Check' # "accepted"
    OBVIOUS
  <2>1. now \in Nat /\ now' \in Nat /\ now <= now'
    <3>1. clock \in Nat /\ clock' \in Nat /\ clock <= clock'
      BY DEF TypeOK, Next, Verify, Tick
    <3> QED BY <3>1, Second DEF now
  <2>2. exp' = exp /\ iat' = iat
    BY DEF Next, Verify, Tick
  <2>3. Expired \/ TooOld
    BY DEF Check
  <2>4. Expired' \/ TooOld'
    BY <2>1, <2>2, <2>3, Durations DEF Expired, TooOld, TypeOK
  <2> QED BY <2>4 DEF Check
<1> QED BY <1>1, Safety, PTL DEF Spec, StaysOld
=============================================================================
