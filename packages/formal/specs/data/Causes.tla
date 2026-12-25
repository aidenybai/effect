------------------------------- MODULE Causes -------------------------------
(***************************************************************************)
(* Cause.ts and Exit.ts.  A cause is a sequence of reasons, a reason has a *)
(* tag and a value: the error, the defect or the fiber id.  Annotations    *)
(* are part of the value.                                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANT Size
ASSUME SizeNat == Size \in Nat \ {0}

VARIABLES call, answer

Value == 1..Size
Reason == [tag : {"Fail", "Die", "Interrupt"}, value : Value]
Causes == Seq(Reason)

Elements(s) == {s[i] : i \in 1..Len(s)}

-----------------------------------------------------------------------------
(* internal/core.ts: causeCombine and dedupeReasons *)

Add(out, r) == IF r \in Elements(out) THEN out ELSE Append(out, r)
Dedupe(s) ==
  LET out[n \in Nat] == IF n = 0 THEN <<>> ELSE Add(out[n - 1], s[n])
  IN  out[Len(s)]
Combine(self, that) ==
  IF self = <<>> THEN that ELSE IF that = <<>> THEN self ELSE Dedupe(self \o that)

(* internal/effect.ts *)

Has(self, tag) == \E i \in 1..Len(self) : self[i].tag = tag
First(self, tag) ==
  self[CHOOSE i \in 1..Len(self) : self[i].tag = tag /\ \A j \in 1..(i - 1) : self[j].tag # tag]

MapReason(r, f) == IF r.tag = "Fail" THEN [tag |-> "Fail", value |-> f[r.value]] ELSE r
MapCause(self, f) == [i \in 1..Len(self) |-> MapReason(self[i], f)]

Squash(self) ==
  IF Has(self, "Fail") THEN First(self, "Fail")
  ELSE IF Has(self, "Die") THEN First(self, "Die")
  ELSE IF self # <<>> THEN [tag |-> "AllInterrupted"] ELSE [tag |-> "Empty"]

Interruptors(self) == {r.value : r \in {q \in Elements(self) : q.tag = "Interrupt"}}

-----------------------------------------------------------------------------
(* Exits *)

Success(v) == [tag |-> "Success", value |-> v]
Failure(c) == [tag |-> "Failure", cause |-> c]
Exits == [tag : {"Success"}, value : Value] \cup [tag : {"Failure"}, cause : Causes]
(* Stands for undefined *)
Void == 1

MapExit(self, f) == IF self.tag = "Success" THEN Success(f[self.value]) ELSE self
MapError(self, f) == IF self.tag = "Success" THEN self ELSE Failure(MapCause(self.cause, f))
MapBoth(self, onFailure, onSuccess) ==
  IF self.tag = "Success" THEN Success(onSuccess[self.value]) ELSE Failure(MapCause(self.cause, onFailure))

Reasons(exit) == IF exit.tag = "Failure" THEN exit.cause ELSE <<>>
Collect(out, exit) == out \o Reasons(exit)
Collected(exits) ==
  LET out[n \in Nat] == IF n = 0 THEN <<>> ELSE Collect(out[n - 1], exits[n])
  IN  out[Len(exits)]
AsVoidAll(exits) == IF Collected(exits) = <<>> THEN Success(Void) ELSE Failure(Collected(exits))

-----------------------------------------------------------------------------
(* One call after another.  Causes.tla.ts makes the same calls to the       *)
(* source, and its answers must be the ones of these definitions.           *)

SmallCauses == UNION {[1..n -> Reason] : n \in 0..2}
TinyExits == [tag : {"Success"}, value : Value] \cup [tag : {"Failure"}, cause : UNION {[1..n -> Reason] : n \in 0..1}]
SmallExits == [tag : {"Success"}, value : Value] \cup [tag : {"Failure"}, cause : SmallCauses]

CauseCalls ==
  [op : {"combine"}, self : SmallCauses, that : SmallCauses]
    \cup [op : {"map"}, self : SmallCauses, f : [Value -> Value]]
    \cup [op : {"squash", "interruptors"}, self : SmallCauses]

ExitCalls ==
  [op : {"mapExit", "mapError"}, exit : SmallExits, f : [Value -> Value]]
    \cup [op : {"mapBoth"}, exit : SmallExits, f : [Value -> Value], g : [Value -> Value]]
    \cup [op : {"asVoidAll"}, exits : UNION {[1..n -> TinyExits] : n \in 0..2}]

(* TLC can't compare a sequence with a record, so each kind of answer has its field *)
Answer(c) ==
  CASE c.op = "combine" -> [cause |-> Combine(c.self, c.that)]
    [] c.op = "map" -> [cause |-> MapCause(c.self, c.f)]
    [] c.op = "squash" -> [squashed |-> Squash(c.self)]
    [] c.op = "interruptors" -> [interruptors |-> Interruptors(c.self)]
    [] c.op = "mapExit" -> [exit |-> MapExit(c.exit, c.f)]
    [] c.op = "mapError" -> [exit |-> MapError(c.exit, c.f)]
    [] c.op = "mapBoth" -> [exit |-> MapBoth(c.exit, c.f, c.g)]
    [] c.op = "asVoidAll" -> [exit |-> AsVoidAll(c.exits)]

NoCall == [op |-> "none"]

Init == call = NoCall /\ answer = [cause |-> <<>>]
Next == call' \in CauseCalls \cup ExitCalls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* combine keeps every reason, and nothing else *)
CombineKeeps ==
  call.op = "combine" => Elements(answer.cause) = Elements(call.self) \cup Elements(call.that)

(* asVoidAll fails when an exit does.  The source breaks this for failures *)
(* with an empty cause: repros/bugs/data-exit-asvoidall-empty-cause.ts.    *)
AsVoidAllFails ==
  call.op = "asVoidAll" /\ (\A i \in 1..Len(call.exits) : call.exits[i] # Failure(<<>>)) =>
    (answer.exit.tag = "Success" <=> \A i \in 1..Len(call.exits) : call.exits[i].tag = "Success")
=============================================================================
