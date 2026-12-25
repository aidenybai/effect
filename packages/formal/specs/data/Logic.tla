------------------------------- MODULE Logic -------------------------------
(***************************************************************************)
(* The operators of Boolean.ts, which Predicate.ts lifts to functions, and *)
(* the loops of every and some, which stop at the first element that       *)
(* decides.                                                                *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Lengths
ASSUME LengthsNat == Lengths \subseteq Nat

VARIABLES call, answer

And(a, b) == IF a THEN b ELSE FALSE
Or(a, b) == IF a THEN TRUE ELSE b
Not(a) == IF a THEN FALSE ELSE TRUE
Nand(a, b) == Not(And(a, b))
Nor(a, b) == Not(Or(a, b))
Xor(a, b) == a # b
Eqv(a, b) == Not(Xor(a, b))
Implies(a, b) == IF a THEN b ELSE TRUE

(* What the loop makes of the last k elements of s, of which it read some.  It goes on after a *)
(* `more`, and gives `more` at the end.                                                         *)
Loop(s, more) ==
  LET n == Len(s)
      l[k \in Nat] ==
        IF k = 0 THEN [value |-> more, read |-> 0]
        ELSE IF s[n - (k - 1)] = more THEN [value |-> l[k - 1].value, read |-> l[k - 1].read + 1]
        ELSE [value |-> Not(more), read |-> 1]
  IN  l[n]
Every(s) == Loop(s, TRUE)
Some(s) == Loop(s, FALSE)

-----------------------------------------------------------------------------
(* One call after another.  Logic.tla.ts makes the same calls to the source *)

Binary == {"and", "or", "nand", "nor", "xor", "eqv", "implies"}
Lists == UNION {[1..n -> BOOLEAN] : n \in Lengths}

Calls ==
  [op : Binary, self : BOOLEAN, that : BOOLEAN]
    \cup [op : {"not"}, self : BOOLEAN]
    \cup [op : {"every", "some"}, list : Lists]

Answer(c) ==
  CASE c.op = "and" -> [value |-> And(c.self, c.that)]
    [] c.op = "or" -> [value |-> Or(c.self, c.that)]
    [] c.op = "nand" -> [value |-> Nand(c.self, c.that)]
    [] c.op = "nor" -> [value |-> Nor(c.self, c.that)]
    [] c.op = "xor" -> [value |-> Xor(c.self, c.that)]
    [] c.op = "eqv" -> [value |-> Eqv(c.self, c.that)]
    [] c.op = "implies" -> [value |-> Implies(c.self, c.that)]
    [] c.op = "not" -> [value |-> Not(c.self)]
    [] c.op = "every" -> Every(c.list)
    [] c.op = "some" -> Some(c.list)

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

(* The loop decides for the whole list, and reads up to the first element that decides *)
Decides(s, more, a) ==
  /\ a.value \in BOOLEAN
  /\ (a.value = more) <=> (\A i \in 1..Len(s) : s[i] = more)
  /\ a.read \in 0..Len(s)
  /\ \A i \in 1..Len(s) : i < a.read => s[i] = more
  /\ a.value # more => a.read > 0 /\ s[a.read] # more
  /\ a.value = more => a.read = Len(s)
EveryDecides == call.op = "every" => Decides(call.list, TRUE, answer)
SomeDecides == call.op = "some" => Decides(call.list, FALSE, answer)
=============================================================================
