--------------------------- MODULE StructsProofs ---------------------------
EXTENDS Structs, TLAPS

(* The number of keys isn't limited here *)
AllOrders == {s \in Seq(Keys) : \A i, j \in 1..Len(s) : s[i] = s[j] => i = j}

AnyInit == keys \in AllOrders /\ entries \in [Keys -> Entries] /\ index = 0 /\ out = Empty

AnySpec == AnyInit /\ [][Next]_vars

Inv ==
  /\ keys \in AllOrders
  /\ entries \in [Keys -> Entries]
  /\ TypeOK
  /\ LastWins
  /\ HasAll

LEMMA PutIsStruct ==
  ASSUME NEW s \in Structs, NEW k \in Keys, NEW v \in Values
  PROVE  /\ Put(s, k, v) \in Structs
         /\ DOMAIN Put(s, k, v) = DOMAIN s \cup {k}
         /\ Put(s, k, v)[k] = v
         /\ \A j \in DOMAIN s : j # k => Put(s, k, v)[j] = s[j]
<1>1. PICK D \in SUBSET Keys : s \in [D -> Values] BY DEF Structs
<1>2. D \cup {k} \in SUBSET Keys BY <1>1
<1>3. Put(s, k, v) \in [D \cup {k} -> Values] BY <1>1 DEF Put
<1>4. Put(s, k, v) \in Structs BY <1>2, <1>3 DEF Structs
<1> QED BY <1>4 DEF Put

LEMMA OrdersAreOrders == Orders \subseteq AllOrders
<1> SUFFICES ASSUME NEW s \in Orders PROVE s \in AllOrders OBVIOUS
<1>1. PICK n \in 0..3 : s \in [1..n -> Keys] BY DEF Orders
<1>2. s \in Seq(Keys) /\ Len(s) = n /\ DOMAIN s = 1..n BY <1>1
<1> QED BY <1>2 DEF Orders, AllOrders

LEMMA InitHolds == AnyInit => Inv
<1> SUFFICES ASSUME AnyInit PROVE Inv OBVIOUS
<1>1. Empty \in [{} -> Values] /\ DOMAIN Empty = {} BY DEF Empty
<1>2. out \in Structs BY <1>1 DEF AnyInit, Structs
<1>3. index \in 0..Len(keys) BY DEF AnyInit, AllOrders
<1>4. LastWins BY <1>1 DEF AnyInit, LastWins
<1>5. HasAll BY DEF AnyInit, HasAll
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF AnyInit, Inv, TypeOK

LEMMA ChooseHolds ==
  ASSUME Inv, Choose
  PROVE  Inv'
<1>1. keys' \in AllOrders /\ entries' \in [Keys -> Entries] /\ index' = 0 /\ out' = out
  BY OrdersAreOrders DEF Choose
<1>2. 0 \in 0..Len(keys') BY <1>1 DEF AllOrders
<1>3. DOMAIN out = {} BY DEF Inv, LastWins, Choose
<1>4. LastWins' /\ HasAll' BY <1>1, <1>3 DEF LastWins, HasAll
<1> QED BY <1>1, <1>2, <1>4 DEF Inv, TypeOK

LEMMA StepHolds ==
  ASSUME Inv, Step
  PROVE  Inv'
<1> DEFINE n == index + 1
           entry == entries[keys[n]]
<1>1. keys \in Seq(Keys) /\ index \in Nat /\ Len(keys) \in Nat /\ n \in 1..Len(keys)
  BY DEF Inv, TypeOK, Step, AllOrders
<1>2. keys[n] \in Keys /\ entry \in Entries BY <1>1 DEF Inv
<1>3. /\ keys' = keys /\ entries' = entries /\ index' = n
      /\ out' = IF entry = Nothing THEN out ELSE Put(out, entry[1], entry[2])
  BY DEF Step
<1>4. out \in Structs BY DEF Inv, TypeOK
<1>5. \A i \in 1..n : i \in 1..index \/ i = n BY <1>1
<1>6. \A i \in 1..index : i \in 1..n BY <1>1
<1>7. \A i \in 1..n : Entry(i)' = Entry(i) BY <1>3 DEF Entry
<1>8. Entry(n) = entry BY DEF Entry
<1>9. \A i \in 1..index : \A j \in (i + 1)..n : j \in (i + 1)..index \/ j = n BY <1>1
<1>10. index' \in 0..Len(keys') BY <1>1, <1>3
<1> HIDE DEF n, entry
<1>11. CASE entry = Nothing
  <2>1. out' = out BY <1>3, <1>11
  <2>2. HasAll'
    BY <1>3, <1>5, <1>7, <1>8, <1>11, <2>1 DEF Inv, HasAll
  <2>3. LastWins'
    <3> SUFFICES ASSUME NEW k \in DOMAIN out
        PROVE  \E i \in 1..n : /\ Entry(i) = <<k, out[k]>>
                               /\ \A j \in (i + 1)..n : Entry(j) = Nothing \/ Entry(j)[1] # k
      BY <1>1, <1>3, <2>1 DEF LastWins, Entry
    <3>1. PICK i \in 1..index : /\ Entry(i) = <<k, out[k]>>
                                /\ \A j \in (i + 1)..index : Entry(j) = Nothing \/ Entry(j)[1] # k
      BY DEF Inv, LastWins
    <3> QED BY <1>6, <1>8, <1>9, <1>11, <3>1
  <2> QED BY <1>3, <1>4, <1>10, <2>1, <2>2, <2>3 DEF Inv, TypeOK
<1>12. CASE entry # Nothing
  <2>1. PICK key \in Keys, value \in Values : entry = <<key, value>>
    BY <1>2, <1>12 DEF Entries
  <2>2. out' = Put(out, key, value) BY <1>3, <1>12, <2>1
  <2>3. /\ out' \in Structs
        /\ DOMAIN out' = DOMAIN out \cup {key}
        /\ out'[key] = value
        /\ \A j \in DOMAIN out : j # key => out'[j] = out[j]
    BY <1>4, <2>2, PutIsStruct
  <2>4. HasAll'
    BY <1>3, <1>5, <1>7, <1>8, <2>1, <2>3 DEF Inv, HasAll
  <2>5. LastWins'
    <3> SUFFICES ASSUME NEW k \in DOMAIN out'
        PROVE  \E i \in 1..n : /\ Entry(i) = <<k, out'[k]>>
                               /\ \A j \in (i + 1)..n : Entry(j) = Nothing \/ Entry(j)[1] # k
      BY <1>1, <1>3 DEF LastWins, Entry
    <3>1. CASE k = key
      <4>1. n \in 1..n /\ \A j \in (n + 1)..n : FALSE BY <1>1 DEF n
      <4>2. Entry(n) = <<k, out'[k]>> BY <1>8, <2>1, <2>3, <3>1
      <4> QED BY <4>1, <4>2
    <3>2. CASE k # key
      <4>1. k \in DOMAIN out /\ out'[k] = out[k] BY <2>3, <3>2
      <4>2. PICK i \in 1..index : /\ Entry(i) = <<k, out[k]>>
                                  /\ \A j \in (i + 1)..index : Entry(j) = Nothing \/ Entry(j)[1] # k
        BY <4>1 DEF Inv, LastWins
      <4>3. Entry(n)[1] # k BY <1>8, <2>1, <3>2
      <4> QED BY <1>6, <1>9, <4>1, <4>2, <4>3
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>3, <1>10, <2>3, <2>4, <2>5 DEF Inv, TypeOK
<1> QED BY <1>11, <1>12

THEOREM LoopIsRight == AnySpec => []Inv
<1>1. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv' OBVIOUS
  <2>1. CASE Next BY <2>1, ChooseHolds, StepHolds DEF Next
  <2>2. CASE UNCHANGED vars
    BY <2>2 DEF vars, Inv, TypeOK, LastWins, HasAll, Entry
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, InitHolds, PTL DEF AnySpec

THEOREM Spec => [](TypeOK /\ LastWins /\ HasAll)
<1>1. Init => AnyInit BY OrdersAreOrders DEF Init, AnyInit
<1>2. Inv => TypeOK /\ LastWins /\ HasAll BY DEF Inv
<1> QED BY <1>1, <1>2, LoopIsRight, PTL DEF Spec, AnySpec

----------------------------------------------------------------------------
(* What the loop gives at its end *)

(* When the new names differ, the output has exactly the entries *)
LEMMA EntriesAreOut ==
  ASSUME Inv, index = Len(keys),
         \A i, j \in 1..Len(keys) :
           Entry(i) # Nothing /\ Entry(j) # Nothing /\ Entry(i)[1] = Entry(j)[1] => i = j
  PROVE  /\ \A k \in DOMAIN out : \E i \in 1..Len(keys) : Entry(i) = <<k, out[k]>>
         /\ \A i \in 1..Len(keys) : Entry(i) # Nothing => Entry(i)[1] \in DOMAIN out /\ out[Entry(i)[1]] = Entry(i)[2]
<1>1. \A k \in DOMAIN out : \E i \in 1..Len(keys) : Entry(i) = <<k, out[k]>>
  BY DEF Inv, LastWins
<1>2. ASSUME NEW i \in 1..Len(keys), Entry(i) # Nothing
      PROVE  Entry(i)[1] \in DOMAIN out /\ out[Entry(i)[1]] = Entry(i)[2]
  <2>1. Entry(i)[1] \in DOMAIN out BY <1>2 DEF Inv, HasAll
  <2>2. PICK j \in 1..Len(keys) : Entry(j) = <<Entry(i)[1], out[Entry(i)[1]]>> BY <1>1, <2>1
  <2>3. Entry(j) # Nothing /\ Entry(j)[1] = Entry(i)[1] BY <2>2 DEF Nothing
  <2>4. i = j BY <1>2, <2>3
  <2> QED BY <2>1, <2>2, <2>4
<1> QED BY <1>1, <1>2

SourceKeys == {keys[i] : i \in 1..Len(keys)}

LEMMA SameFunctions ==
  ASSUME NEW f \in Structs, NEW g \in Structs, DOMAIN f = DOMAIN g, \A k \in DOMAIN f : f[k] = g[k]
  PROVE  f = g
BY DEF Structs

(* `pick`: the entry of a chosen key is the key with its value *)
THEOREM PickIsRight ==
  ASSUME Inv, index = Len(keys),
         NEW self \in Structs, DOMAIN self = SourceKeys, NEW ks,
         \A k \in Keys : entries[k] = IF k \in ks /\ k \in DOMAIN self THEN <<k, self[k]>> ELSE Nothing
  PROVE  out = Pick(self, ks)
<1>1. keys \in Seq(Keys) /\ \A i \in 1..Len(keys) : keys[i] \in Keys /\ keys[i] \in DOMAIN self
  BY DEF Inv, AllOrders, SourceKeys
<1>2. \A i \in 1..Len(keys) : Entry(i) = IF keys[i] \in ks THEN <<keys[i], self[keys[i]]>> ELSE Nothing
  BY <1>1 DEF Entry
<1>3. \A i, j \in 1..Len(keys) :
        Entry(i) # Nothing /\ Entry(j) # Nothing /\ Entry(i)[1] = Entry(j)[1] => i = j
  BY <1>2 DEF Inv, AllOrders
<1>4. /\ \A k \in DOMAIN out : \E i \in 1..Len(keys) : Entry(i) = <<k, out[k]>>
      /\ \A i \in 1..Len(keys) : Entry(i) # Nothing => Entry(i)[1] \in DOMAIN out /\ out[Entry(i)[1]] = Entry(i)[2]
  BY <1>3, EntriesAreOut
<1>5. \A k \in DOMAIN out : k \in DOMAIN self /\ k \in ks /\ out[k] = self[k]
  <2> SUFFICES ASSUME NEW k \in DOMAIN out PROVE k \in DOMAIN self /\ k \in ks /\ out[k] = self[k] OBVIOUS
  <2>1. PICK i \in 1..Len(keys) : Entry(i) = <<k, out[k]>> BY <1>4
  <2>2. keys[i] \in ks BY <1>2, <2>1 DEF Nothing
  <2> QED BY <1>1, <1>2, <2>1, <2>2
<1>6. \A k \in DOMAIN self : k \in ks => k \in DOMAIN out
  <2> SUFFICES ASSUME NEW k \in DOMAIN self, k \in ks PROVE k \in DOMAIN out OBVIOUS
  <2>1. PICK i \in 1..Len(keys) : keys[i] = k BY DEF SourceKeys
  <2>2. Entry(i) = <<k, self[k]>> BY <1>2, <2>1
  <2> QED BY <1>4, <2>2 DEF Nothing
<1>7. DOMAIN out = DOMAIN self \cap ks BY <1>5, <1>6
<1>8. PICK D \in SUBSET Keys : self \in [D -> Values] BY DEF Structs
<1>9. Pick(self, ks) \in [D \cap ks -> Values] /\ D \cap ks \in SUBSET Keys BY <1>8 DEF Pick
<1>10. Pick(self, ks) \in Structs BY <1>9 DEF Structs
<1> QED BY <1>5, <1>7, <1>10, SameFunctions DEF Pick, Inv, TypeOK

----------------------------------------------------------------------------
(* The laws of the functions *)

THEOREM PickAndOmit ==
  ASSUME NEW s \in Structs, NEW ks
  PROVE  /\ Assign(Pick(s, ks), Omit(s, ks)) = s
         /\ Assign(Omit(s, ks), Pick(s, ks)) = s
         /\ Omit(s, ks) = Pick(s, DOMAIN s \ ks)
         /\ DOMAIN Pick(s, ks) \cap DOMAIN Omit(s, ks) = {}
<1>1. PICK D \in SUBSET Keys : s \in [D -> Values] BY DEF Structs
<1>2. DOMAIN s = D /\ s = [k \in D |-> s[k]] BY <1>1
<1>3. (D \cap ks) \cup (D \ ks) = D /\ (D \ ks) \cup (D \cap ks) = D /\ D \cap (D \ ks) = D \ ks OBVIOUS
<1>4. DOMAIN Pick(s, ks) = D \cap ks /\ DOMAIN Omit(s, ks) = D \ ks BY <1>2 DEF Pick, Omit
<1>5. Assign(Pick(s, ks), Omit(s, ks)) = [k \in D |-> s[k]]
  BY <1>2, <1>3, <1>4 DEF Assign, Pick, Omit
<1>6. Assign(Omit(s, ks), Pick(s, ks)) = [k \in D |-> s[k]]
  BY <1>2, <1>3, <1>4 DEF Assign, Pick, Omit
<1>7. Omit(s, ks) = Pick(s, DOMAIN s \ ks) BY <1>2, <1>3 DEF Pick, Omit
<1> QED BY <1>2, <1>4, <1>5, <1>6, <1>7

THEOREM PickTwice ==
  ASSUME NEW s \in Structs, NEW js, NEW ks
  PROVE  /\ Pick(Pick(s, js), ks) = Pick(s, js \cap ks)
         /\ Omit(Omit(s, js), ks) = Omit(s, js \cup ks)
<1>1. (DOMAIN s \cap js) \cap ks = DOMAIN s \cap (js \cap ks) OBVIOUS
<1>2. (DOMAIN s \ js) \ ks = DOMAIN s \ (js \cup ks) OBVIOUS
<1>3. DOMAIN Pick(s, js) = DOMAIN s \cap js /\ DOMAIN Omit(s, js) = DOMAIN s \ js BY DEF Pick, Omit
<1>4. Pick(Pick(s, js), ks) = Pick(s, js \cap ks) BY <1>1, <1>3 DEF Pick
<1>5. Omit(Omit(s, js), ks) = Omit(s, js \cup ks) BY <1>2, <1>3 DEF Omit
<1> QED BY <1>4, <1>5

(* `assign` is a monoid, where the later struct wins *)
THEOREM AssignIsMonoid ==
  ASSUME NEW a \in Structs, NEW b \in Structs, NEW c \in Structs
  PROVE  /\ Assign(Assign(a, b), c) = Assign(a, Assign(b, c))
         /\ Assign(a, Empty) = a
         /\ Assign(Empty, a) = a
         /\ Assign(a, a) = a
         /\ Assign(a, b) \in Structs
<1>1. PICK A \in SUBSET Keys, B \in SUBSET Keys, C \in SUBSET Keys :
        a \in [A -> Values] /\ b \in [B -> Values] /\ c \in [C -> Values]
  BY DEF Structs
<1>2. DOMAIN a = A /\ DOMAIN b = B /\ DOMAIN c = C /\ a = [k \in A |-> a[k]] BY <1>1
<1>3. DOMAIN Assign(a, b) = A \cup B /\ DOMAIN Assign(b, c) = B \cup C BY <1>2 DEF Assign
<1>4. (A \cup B) \cup C = A \cup (B \cup C) OBVIOUS
<1>5. Assign(Assign(a, b), c) = [k \in (A \cup B) \cup C |-> IF k \in C THEN c[k] ELSE Assign(a, b)[k]]
  BY <1>2, <1>3 DEF Assign
<1>6. Assign(a, Assign(b, c)) = [k \in A \cup (B \cup C) |-> IF k \in B \cup C THEN Assign(b, c)[k] ELSE a[k]]
  BY <1>2, <1>3 DEF Assign
<1>7. \A k \in A \cup B : Assign(a, b)[k] = IF k \in B THEN b[k] ELSE a[k] BY <1>2 DEF Assign
<1>8. \A k \in B \cup C : Assign(b, c)[k] = IF k \in C THEN c[k] ELSE b[k] BY <1>2 DEF Assign
<1>9. \A k \in A \cup (B \cup C) :
        (IF k \in C THEN c[k] ELSE Assign(a, b)[k]) = (IF k \in B \cup C THEN Assign(b, c)[k] ELSE a[k])
  BY <1>7, <1>8
<1>10. Assign(Assign(a, b), c) = Assign(a, Assign(b, c)) BY <1>4, <1>5, <1>6, <1>9
<1>11. DOMAIN Empty = {} /\ A \cup {} = A /\ {} \cup A = A /\ A \cup A = A BY DEF Empty
<1>12. Assign(a, Empty) = a BY <1>2, <1>11 DEF Assign
<1>13. Assign(Empty, a) = a BY <1>2, <1>11 DEF Assign
<1>14. Assign(a, a) = a BY <1>2, <1>11 DEF Assign
<1>15. Assign(a, b) \in [A \cup B -> Values] /\ A \cup B \in SUBSET Keys BY <1>1, <1>2 DEF Assign
<1>16. Assign(a, b) \in Structs BY <1>15 DEF Structs
<1> QED BY <1>10, <1>12, <1>13, <1>14, <1>16

THEOREM MapIsFunctor ==
  ASSUME NEW s \in Structs, NEW f \in [Values -> Values], NEW g \in [Values -> Values]
  PROVE  /\ Map(s, [v \in Values |-> v]) = s
         /\ Map(Map(s, f), g) = Map(s, [v \in Values |-> g[f[v]]])
<1>1. PICK D \in SUBSET Keys : s \in [D -> Values] BY DEF Structs
<1>2. DOMAIN s = D /\ s = [k \in D |-> s[k]] /\ \A k \in D : s[k] \in Values BY <1>1
<1>3. Map(s, [v \in Values |-> v]) = [k \in D |-> s[k]] BY <1>2 DEF Map
<1>4. DOMAIN Map(s, f) = D /\ \A k \in D : Map(s, f)[k] = f[s[k]] BY <1>2 DEF Map
<1>5. Map(Map(s, f), g) = Map(s, [v \in Values |-> g[f[v]]]) BY <1>2, <1>4 DEF Map
<1> QED BY <1>2, <1>3, <1>5

(* Renaming the keys to other names loses nothing, and the opposite names give the struct back *)
THEOREM RenameHasInverse ==
  ASSUME NEW s \in Structs, NEW names \in [Keys -> Keys], NEW back \in [Keys -> Keys],
         \A k \in DOMAIN s : back[names[k]] = k
  PROVE  /\ \A k \in DOMAIN s : Rename(s, names)[names[k]] = s[k]
         /\ Rename(Rename(s, names), back) = s
<1>1. PICK D \in SUBSET Keys : s \in [D -> Values] BY DEF Structs
<1>2. DOMAIN s = D /\ s = [k \in D |-> s[k]] BY <1>1
<1>3. \A j, k \in D : names[j] = names[k] => j = k BY <1>2
<1> DEFINE r == Rename(s, names)
<1>4. DOMAIN r = {names[k] : k \in D} BY <1>2 DEF Rename
<1>5. ASSUME NEW k \in D PROVE names[k] \in DOMAIN r /\ r[names[k]] = s[k]
  <2>1. names[k] \in {names[j] : j \in D} OBVIOUS
  <2>2. (CHOOSE j \in D : names[j] = names[k]) = k BY <1>3
  <2>3. r[names[k]] = s[CHOOSE j \in D : names[j] = names[k]] BY <1>2, <2>1 DEF Rename
  <2> QED BY <1>4, <2>1, <2>2, <2>3
<1> HIDE DEF r
<1>6. {back[n] : n \in DOMAIN r} = D BY <1>2, <1>4
<1>7. ASSUME NEW k \in D PROVE r[CHOOSE n \in DOMAIN r : back[n] = k] = s[k]
  <2>1. names[k] \in DOMAIN r /\ back[names[k]] = k BY <1>2, <1>5
  <2>2. \A n \in DOMAIN r : back[n] = k => n = names[k] BY <1>2, <1>4
  <2>3. (CHOOSE n \in DOMAIN r : back[n] = k) = names[k] BY <2>1, <2>2
  <2> QED BY <1>5, <2>3
<1>8. Rename(r, back) = [k \in D |-> r[CHOOSE n \in DOMAIN r : back[n] = k]] BY <1>6 DEF Rename
<1>9. Rename(r, back) = [k \in D |-> s[k]] BY <1>7, <1>8
<1> QED BY <1>2, <1>5, <1>9 DEF r
=============================================================================
