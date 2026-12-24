------------------------------ MODULE Structs ------------------------------
(***************************************************************************)
(* The loop `buildStruct` of `Struct.ts`, which is behind `pick`, `omit`,  *)
(* `map`, `evolve`, `evolveKeys`, `evolveEntries` and `renameKeys`.        *)
(*                                                                         *)
(* A struct is a function from its keys to values.  The loop goes through  *)
(* the keys of the source in their order, asks for the entry that comes    *)
(* from each (or none), and assigns it to the output.                      *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS Keys, Values

VARIABLES keys,     \* The keys of the source in their order
          entries,  \* What the callback gives for each key: << >> or <<key, value>>
          index,    \* How many keys are done
          out

vars == <<keys, entries, index, out>>

Structs == UNION {[D -> Values] : D \in SUBSET Keys}

Nothing == << >>

Entries == {Nothing} \cup (Keys \X Values)

Empty == [k \in {} |-> Nothing]

(* InternalRecord.assignProperty(self, key, value) *)
Put(self, key, value) ==
  [k \in DOMAIN self \cup {key} |-> IF k = key THEN value ELSE self[k]]

Orders ==
  {s \in UNION {[1..n -> Keys] : n \in 0..3} : \A i, j \in DOMAIN s : s[i] = s[j] => i = j}

Init ==
  /\ keys \in Orders
  /\ entries \in [Keys -> Entries]
  /\ index = 0
  /\ out = Empty

(* The program starts without keys, and makes a call *)
Choose ==
  /\ index = 0
  /\ keys = << >>
  /\ keys' \in Orders
  /\ entries' \in [Keys -> Entries]
  /\ UNCHANGED <<index, out>>

Step ==
  /\ index < Len(keys)
  /\ index' = index + 1
  /\ LET entry == entries[keys[index + 1]] IN
     out' = IF entry = Nothing THEN out ELSE Put(out, entry[1], entry[2])
  /\ UNCHANGED <<keys, entries>>

Next == Choose \/ Step

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------

(* The functions of Struct.ts, by what they promise *)

Pick(self, ks) == [k \in DOMAIN self \cap ks |-> self[k]]

Omit(self, ks) == [k \in DOMAIN self \ ks |-> self[k]]

Assign(self, that) ==
  [k \in DOMAIN self \cup DOMAIN that |-> IF k \in DOMAIN that THEN that[k] ELSE self[k]]

Map(self, f) == [k \in DOMAIN self |-> f[self[k]]]

(* `names` gives the new name of each key *)
Rename(self, names) ==
  [n \in {names[k] : k \in DOMAIN self} |-> self[CHOOSE k \in DOMAIN self : names[k] = n]]

IsInjective(names, ks) == \A j, k \in ks : names[j] = names[k] => j = k

----------------------------------------------------------------------------

TypeOK ==
  /\ index \in 0..Len(keys)
  /\ out \in Structs

Entry(i) == entries[keys[i]]

(* Each value comes from the last entry with this key *)
LastWins ==
  \A k \in DOMAIN out : \E i \in 1..index :
    /\ Entry(i) = <<k, out[k]>>
    /\ \A j \in (i + 1)..index : Entry(j) = Nothing \/ Entry(j)[1] # k

(* No entry is lost *)
HasAll == \A i \in 1..index : Entry(i) # Nothing => Entry(i)[1] \in DOMAIN out
=============================================================================
