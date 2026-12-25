------------------------------ MODULE Calendar ------------------------------
(***************************************************************************)
(* The calendar units of DateTime: adding months and years, and the start, *)
(* the end and the nearest start of a week, a month and a year.            *)
(*                                                                         *)
(* A date is the month, counted from the start of year 0, and the day in   *)
(* that month.  DayNumber counts the days from 1970-01-01.                 *)
(***************************************************************************)
EXTENDS Integers

CONSTANTS Years, Amounts
ASSUME ConstantsNat == Years \subseteq Nat /\ Amounts \subseteq Nat

VARIABLES call, answer

-----------------------------------------------------------------------------
(* The proleptic Gregorian calendar *)
Year(month) == month \div 12
IsLeap(y) == y % 4 = 0 /\ (y % 100 # 0 \/ y % 400 = 0)
LeapDay(y) == IF IsLeap(y) THEN 1 ELSE 0
DaysIn(month) ==
  LET m == month % 12 IN
  IF m = 1 THEN 28 + LeapDay(Year(month)) ELSE IF m \in {3, 5, 8, 10} THEN 30 ELSE 31

(* From the first of January of year 0 *)
DaysBeforeYear(y) == 365 * y + ((y - 1) \div 4) - ((y - 1) \div 100) + ((y - 1) \div 400) + 1
DaysBeforeMonth(m) ==
  CASE m = 0 -> 0 [] m = 1 -> 31 [] m = 2 -> 59 [] m = 3 -> 90 [] m = 4 -> 120 [] m = 5 -> 151
    [] m = 6 -> 181 [] m = 7 -> 212 [] m = 8 -> 243 [] m = 9 -> 273 [] m = 10 -> 304 [] m = 11 -> 334
FirstDay(month) ==
  DaysBeforeYear(Year(month)) + DaysBeforeMonth(month % 12)
    + (IF month % 12 > 1 THEN LeapDay(Year(month)) ELSE 0) - 719528

IsDate(d) == d.month \in Int /\ d.day \in 1..DaysIn(d.month)
DayNumber(d) == FirstDay(d.month) + d.day - 1
Weekday(n) == (n + 4) % 7
Before(a, b) == a.month < b.month \/ (a.month = b.month /\ a.day < b.day)

-----------------------------------------------------------------------------
(* add *)
LastDay(month) == [month |-> month, day |-> DaysIn(month)]
ClampTo(month, day) == LET last == LastDay(month) IN IF day < last.day THEN [last EXCEPT !.day = day] ELSE last
AddMonths(d, n) == ClampTo(d.month + n, d.day)
AddYears(d, n) == ClampTo((Year(d.month) + n) * 12 + (d.month % 12), d.day)

(* startOfDate and endOfDate *)
First(month) == [month |-> month, day |-> 1]
StartOf(d, unit) == IF unit = "month" THEN First(d.month) ELSE First(d.month - (d.month % 12))
EndOf(d, unit) == IF unit = "month" THEN LastDay(d.month) ELSE LastDay(d.month - (d.month % 12) + 11)
Following(d, unit) == IF unit = "month" THEN First(d.month + 1) ELSE First(d.month - (d.month % 12) + 12)
NearestOf(d, unit) ==
  IF DayNumber(d) - DayNumber(StartOf(d, unit)) < (DayNumber(EndOf(d, unit)) + 1) - DayNumber(d)
  THEN StartOf(d, unit) ELSE Following(d, unit)

(* The same for weeks, on day numbers *)
StartOfWeek(n, first) == n - ((Weekday(n) - first + 7) % 7)
EndOfWeek(n, first) == n - ((Weekday(n) - first + 7) % 7) + 6
NearestWeek(n, first) ==
  LET start == StartOfWeek(n, first)  next == EndOfWeek(n, first) + 1 IN
  IF n - start < next - n THEN start ELSE next

-----------------------------------------------------------------------------
Signed(S) == S \cup {-n : n \in S}
Months == UNION {{y * 12 + m : m \in 0..11} : y \in Signed(Years)}
Dates == {d \in [month : Months, day : 1..31] : d.day <= DaysIn(d.month)}
Units == {"month", "year"}

Calls ==
  [op : {"number", "weekday"}, date : Dates]
    \cup [op : {"addDays", "addWeeks", "addMonths", "addYears"}, date : Dates, amount : Signed(Amounts)]
    \cup [op : {"startOf", "endOf", "nearest"}, date : Dates, unit : Units]
    \cup [op : {"startOfWeek", "endOfWeek", "nearestWeek"}, date : Dates, first : 0..6]

Answer(c) ==
  CASE c.op = "number" -> [number |-> DayNumber(c.date)]
    [] c.op = "weekday" -> [weekday |-> Weekday(DayNumber(c.date))]
    [] c.op = "addDays" -> [number |-> DayNumber(c.date) + c.amount]
    [] c.op = "addWeeks" -> [number |-> DayNumber(c.date) + c.amount * 7]
    [] c.op = "addMonths" -> [date |-> AddMonths(c.date, c.amount)]
    [] c.op = "addYears" -> [date |-> AddYears(c.date, c.amount)]
    [] c.op = "startOf" -> [date |-> StartOf(c.date, c.unit)]
    [] c.op = "endOf" -> [date |-> EndOf(c.date, c.unit)]
    [] c.op = "nearest" -> [date |-> NearestOf(c.date, c.unit)]
    [] c.op = "startOfWeek" -> [number |-> StartOfWeek(DayNumber(c.date), c.first)]
    [] c.op = "endOfWeek" -> [number |-> EndOfWeek(DayNumber(c.date), c.first)]
    [] c.op = "nearestWeek" -> [number |-> NearestWeek(DayNumber(c.date), c.first)]

NoCall == [op |-> "none"]
Init == call = NoCall /\ answer = [none |-> TRUE]
Next == call' \in Calls /\ answer' = Answer(call')
Spec == Init /\ [][Next]_<<call, answer>>

(* The model checker makes one call from the start, as every other state has the same calls *)
FirstCall == call = NoCall

-----------------------------------------------------------------------------
(* Adding months moves the month by the amount, and keeps the day if the month has it *)
Moves(d, n, r) ==
  /\ IsDate(r) /\ r.month = d.month + n
  /\ r.day <= d.day /\ (d.day <= DaysIn(r.month) => r.day = d.day)
  /\ (d.day > DaysIn(r.month) => r.day = DaysIn(r.month))
AddMonthsIsRight == call.op = "addMonths" => Moves(call.date, call.amount, answer.date)
(* A year is 12 months *)
AddYearsIsRight == call.op = "addYears" => Moves(call.date, 12 * call.amount, answer.date)

(* The unit starts in the month before or at the date, and the next one after it *)
StartsUnit(r, unit) == IsDate(r) /\ r.day = 1 /\ (unit = "year" => r.month % 12 = 0)
StartOfIsRight ==
  call.op = "startOf" => /\ StartsUnit(answer.date, call.unit)
                         /\ ~Before(call.date, answer.date) /\ Before(call.date, Following(call.date, call.unit))
(* The day after the end starts the next unit *)
EndOfIsRight ==
  call.op = "endOf" => /\ IsDate(answer.date) /\ ~Before(answer.date, call.date)
                       /\ StartsUnit(Following(call.date, call.unit), call.unit)
                       /\ DayNumber(answer.date) + 1 = DayNumber(Following(call.date, call.unit))
Distance(a, b) == IF a < b THEN b - a ELSE a - b
NearestIsRight ==
  call.op = "nearest" =>
    LET n == DayNumber(call.date)  r == answer.date IN
    /\ StartsUnit(r, call.unit)
    /\ \A other \in {StartOf(call.date, call.unit), Following(call.date, call.unit)} :
         Distance(n, DayNumber(r)) <= Distance(n, DayNumber(other))
WeekIsRight ==
  /\ call.op = "startOfWeek" =>
       LET n == DayNumber(call.date)  r == answer.number IN Weekday(r) = call.first /\ r <= n /\ n < r + 7
  /\ call.op = "endOfWeek" =>
       LET n == DayNumber(call.date)  r == answer.number IN Weekday(r + 1) = call.first /\ n <= r /\ r < n + 7
  /\ call.op = "nearestWeek" =>
       LET n == DayNumber(call.date)  r == answer.number IN Weekday(r) = call.first /\ Distance(n, r) <= 3
=============================================================================
