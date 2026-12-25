------------------------ MODULE MultipartSearchProofs ------------------------
EXTENDS MultipartSearch, TLAPS

(* A match that starts before the candidate would need its first byte twice. *)
LEMMA KeepsTheStart ==
  ASSUME FirstIsUnique, TypeOK, NEW s \in Nat, Match(s), position <= s, s < received,
         \A t \in Nat: ~IsWhole(t)
  PROVE  /\ Candidate(received - 1 - s)
         /\ \A i \in 0..(Size - 1): Candidate(i) => received - 1 - i <= s
<1> USE Types DEF TypeOK
<1>1. s + Size > received
  BY DEF IsWhole
<1>2. \A i \in 0..(Size - 1): Text[s + i] = Needle[i]
  BY DEF Match
<1> DEFINE k == received - 1 - s
<1>3. k \in 0..(Size - 1) /\ s + k = received - 1 /\ s + 0 = s
  BY <1>1
<1>4. Text[received - 1] = Needle[k] /\ Text[s] = Needle[0]
  BY <1>2, <1>3
<1>5. Candidate(k)
  BY <1>3, <1>4 DEF Candidate
<1>6. ASSUME NEW i \in 0..(Size - 1), Candidate(i), received - 1 - i > s PROVE FALSE
  <2> DEFINE j == received - 1 - i - s
  <2>1. j \in 1..(Size - 1) /\ s + j = received - 1 - i
    BY <1>1, <1>6
  <2>2. Text[s + j] = Needle[j]
    BY <1>2, <2>1
  <2>3. Text[s + j] = Needle[0]
    BY <1>6, <2>1 DEF Candidate
  <2> QED BY <2>1, <2>2, <2>3 DEF FirstIsUnique
<1> QED BY <1>5, <1>6

THEOREM Safety == ASSUME FirstIsUnique PROVE Spec => []Inv
<1>1. Init => Inv
  BY DEF Init, Inv, TypeOK, NothingIsLost, FindsOnlyMatches
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2> USE Types DEF Inv, TypeOK
  <2>1. ASSUME NEW count \in Nat, Receive(count) PROVE Inv'
    BY <2>1 DEF Receive, NothingIsLost, FindsOnlyMatches, Covered
  <2>2. ASSUME NEW s \in Nat, Report(s) PROVE Inv'
    <3>1. TypeOK' /\ FindsOnlyMatches'
      BY <2>2 DEF Report, IsWhole, FindsOnlyMatches
    <3>2. ASSUME NEW t \in Nat, Match(t), t < position' PROVE t \in found' \/ Covered(t)'
      <4>1. CASE t < position
        BY <2>2, <3>2, <4>1 DEF Report, NothingIsLost, Covered
      <4>2. CASE position <= t /\ t < s
        BY <2>2, <3>2, <4>2 DEF Report
      <4>3. CASE s <= t
        BY <2>2, <3>2, <4>3 DEF Report, Covered
      <4> QED BY <4>1, <4>2, <4>3
    <3> QED BY <3>1, <3>2 DEF NothingIsLost, Match
  <2>3. CASE Keep
    <3>1. received' = received /\ found' = found /\ position' \in position..received
      BY <2>3 DEF Keep, Candidate
    <3>2. ASSUME NEW s \in Nat, Match(s), position <= s PROVE position' <= s
      <4>1. CASE s < received
        <5>1. \A t \in Nat: ~IsWhole(t)
          BY <2>3 DEF Keep
        <5>2. /\ Candidate(received - 1 - s)
              /\ \A i \in 0..(Size - 1): Candidate(i) => received - 1 - i <= s
          BY <3>2, <4>1, <5>1, KeepsTheStart
        <5>3. received - 1 - s \in 0..(Size - 1)
          BY <5>2 DEF Candidate
        <5> QED BY <2>3, <5>2, <5>3 DEF Keep
      <4> QED BY <3>1, <4>1
    <3> QED BY <3>1, <3>2 DEF NothingIsLost, FindsOnlyMatches, Covered
  <2>4. CASE UNCHANGED vars
    BY <2>4 DEF vars, NothingIsLost, FindsOnlyMatches, Covered
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec
=============================================================================
