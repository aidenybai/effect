----------------------------- MODULE MCSnowflake -----------------------------
EXTENDS Snowflake

SmallInit == Init /\ at = 0
SmallNat == 0..3
Short == at <= 3

(* The numbers of ids are in the order of their pairs, whatever the machine. *)
NumbersIncrease ==
  [][last[1] >= 0 => Id(last[1], 1, last[2]) < Id(last'[1], 1, last'[2])]_vars
===============================================================================
