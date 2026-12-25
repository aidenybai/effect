----------------------------- MODULE Ancestors -----------------------------
(***************************************************************************)
(* How `Formatter.formatJson` finds circular references.                   *)
(*                                                                         *)
(* `JSON.stringify` calls the replacer with a value and the object that    *)
(* holds it, but it never says that it is done with an object.  So the     *)
(* list `ancestors` of the replacer may have objects at its end that are   *)
(* no longer around the value, and the replacer takes them off when it is  *)
(* called: down to the holder.  `path` is what `JSON.stringify` knows, the *)
(* objects around the value.                                               *)
(*                                                                         *)
(* An object with a getter is replaced by a view of it, and the view is    *)
(* what holds the values.  The view of object `o` is `-o`.                 *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS Objects,  \* The objects in the input
          Viewed    \* Those with a getter

ASSUME ObjectsAreNumbers == Objects \subseteq Nat \ {0}
ASSUME ViewedAreObjects == Viewed \subseteq Objects

VARIABLES path, ancestors

vars == <<path, ancestors>>

(* What holds the input itself, which is in no list *)
Root == 0

Range(s) == {s[i] : i \in DOMAIN s}

Entries(o) == IF o \in Viewed THEN <<o, -o>> ELSE <<o>>

Holder == IF path = << >> THEN Root ELSE path[Len(path)]

(* while (ancestors.length > 0 && ancestors[ancestors.length - 1] !== this) ancestors.pop() *)
Kept(s, holder) ==
  LET ends == {k \in 0..Len(s) : k = 0 \/ s[k] = holder}
      end == CHOOSE k \in ends : \A j \in ends : j <= k
  IN SubSeq(s, 1, end)

(* The replacer is called with the object o *)
Visit(o) ==
  LET kept == Kept(ancestors, Holder) IN
  IF o \in Range(kept)
  THEN /\ ancestors' = kept
       /\ path' = path
  ELSE /\ ancestors' = kept \o Entries(o)
       /\ path' = path \o Entries(o)

(* JSON.stringify is done with the innermost object *)
Leave ==
  /\ path # << >>
  /\ path' = SubSeq(path, 1, Len(path) - (IF Holder < 0 THEN 2 ELSE 1))
  /\ ancestors' = ancestors

Init == path = << >> /\ ancestors = << >>

Next == (\E o \in Objects : Visit(o)) \/ Leave

Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------

TypeOK ==
  /\ path \in Seq(Int)
  /\ ancestors \in Seq(Int)

(* The replacer never forgets an object around the value *)
PathIsAPrefix ==
  /\ Len(path) <= Len(ancestors)
  /\ \A i \in 1..Len(path) : ancestors[i] = path[i]

(* No object is inside itself, so the output is finite *)
NoObjectTwice == \A i, j \in 1..Len(path) : path[i] = path[j] => i = j

(* An object is left out exactly when it is around itself.  One that is only written before stays. *)
LeavesOutCircles ==
  [][\A o \in Objects : Visit(o) => (path' = path <=> o \in Range(path))]_vars
=============================================================================
