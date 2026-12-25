--------------------------- MODULE ChatReplyProofs ---------------------------
EXTENDS ChatReply, TLAPS

THEOREM Safety == Spec => []Inv
<1> USE LengthIsNat DEF Inv, TypeOK, Honest, Adds, Delivered, Over, None
<1>1. Init => Inv
  BY DEF Init
<1>2. Inv /\ [Next]_vars => Inv'
  <2> SUFFICES ASSUME Inv, [Next]_vars PROVE Inv'
    OBVIOUS
  <2>1. CASE Arrive BY <2>1 DEF Arrive
  <2>2. CASE End BY <2>2 DEF End
  <2>3. CASE Send BY <2>3 DEF Send
  <2>4. CASE Confirm BY <2>4 DEF Confirm
  <2>5. CASE Drop BY <2>5 DEF Drop
  <2>6. CASE Refuse BY <2>6 DEF Refuse
  <2>7. CASE Finish BY <2>7 DEF Finish
  <2>8. CASE UNCHANGED vars BY <2>8 DEF vars
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF Next
<1> QED BY <1>1, <1>2, PTL DEF Spec

THEOREM NothingDisappears == Spec => Grows
<1>1. Inv /\ [Next]_vars => [shown' >= shown]_vars
  BY LengthIsNat DEF Inv, TypeOK, Honest, Adds, None, Next, vars, Arrive, End, Send, Confirm, Drop, Refuse, Finish
<1> QED BY <1>1, Safety, PTL DEF Spec, Grows
=============================================================================
