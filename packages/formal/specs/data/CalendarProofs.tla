--------------------------- MODULE CalendarProofs ---------------------------
EXTENDS Calendar, DivisionProofs, NaturalsInduction

LEMMA YearMonth ==
  ASSUME NEW month \in Int
  PROVE  /\ Year(month) \in Int /\ month % 12 \in 0..11 /\ month = 12 * Year(month) + (month % 12)
  BY DEF Year

LEMMA MonthOf ==
  ASSUME NEW y \in Int, NEW m \in 0..11
  PROVE  Year(y * 12 + m) = y /\ (y * 12 + m) % 12 = m
<1> DEFINE v == y * 12 + m
<1>1. v \in Int /\ v = (v \div 12) * 12 + (v % 12) /\ v \div 12 \in Int /\ v % 12 \in 0..11
  OBVIOUS
<1>2. v = y * 12 + m
  OBVIOUS
<1> HIDE DEF v
<1>3. v \div 12 = y /\ v % 12 = m
  <2>1. (v \div 12) * 12 + (v % 12) = y * 12 + m
    BY <1>1, <1>2
  <2>2. 12 \in Nat /\ 12 > 0 /\ 0..11 = 0..(12 - 1)
    OBVIOUS
  <2> QED BY <1>1, <2>1, <2>2, DivModUnique
<1> QED BY <1>3 DEF Year, v

LEMMA NextMonth ==
  ASSUME NEW month \in Int
  PROVE  /\ month % 12 < 11 => Year(month + 1) = Year(month) /\ (month + 1) % 12 = (month % 12) + 1
         /\ month % 12 = 11 => Year(month + 1) = Year(month) + 1 /\ (month + 1) % 12 = 0
  BY DEF Year

LEMMA DaysInRange ==
  ASSUME NEW month \in Int
  PROVE  DaysIn(month) \in 28..31 /\ LeapDay(Year(month)) \in 0..1
<1>1. LeapDay(Year(month)) \in 0..1
  BY DEF LeapDay
<1> QED BY <1>1 DEF DaysIn

(* The 365 days of a year, and one more in a leap year *)
THEOREM YearLength ==
  ASSUME NEW y \in Int
  PROVE  DaysBeforeYear(y) \in Int /\ DaysBeforeYear(y + 1) = DaysBeforeYear(y) + 365 + LeapDay(y)
<1>1. y \div 4 = ((y - 1) \div 4) + (IF y % 4 = 0 THEN 1 ELSE 0)
  OBVIOUS
<1>2. y \div 100 = ((y - 1) \div 100) + (IF y % 100 = 0 THEN 1 ELSE 0)
  OBVIOUS
<1>3. y \div 400 = ((y - 1) \div 400) + (IF y % 400 = 0 THEN 1 ELSE 0)
  OBVIOUS
<1>4. (y % 400 = 0 => y % 100 = 0) /\ (y % 100 = 0 => y % 4 = 0)
  OBVIOUS
<1>5. /\ (y - 1) \div 4 \in Int /\ (y - 1) \div 100 \in Int /\ (y - 1) \div 400 \in Int
      /\ y % 4 \in Int /\ y % 100 \in Int /\ y % 400 \in Int
  OBVIOUS
<1>6. DaysBeforeYear(y + 1) = 365 * (y + 1) + (y \div 4) - (y \div 100) + (y \div 400) + 1
  <2>1. (y + 1) - 1 = y
    OBVIOUS
  <2> QED BY <2>1 DEF DaysBeforeYear
<1>7. LeapDay(y) = IF y % 4 = 0 /\ (y % 100 # 0 \/ y % 400 = 0) THEN 1 ELSE 0
  BY DEF LeapDay, IsLeap
<1>8. DaysBeforeYear(y) = 365 * y + ((y - 1) \div 4) - ((y - 1) \div 100) + ((y - 1) \div 400) + 1
  BY DEF DaysBeforeYear
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8

(* The calendar repeats after 400 years, on the same days of the week *)
THEOREM Cycle ==
  ASSUME NEW y \in Int
  PROVE  DaysBeforeYear(y + 400) = DaysBeforeYear(y) + 146097 /\ 146097 % 7 = 0 /\ LeapDay(y + 400) = LeapDay(y)
<1>1. /\ (y + 400 - 1) \div 4 = ((y - 1) \div 4) + 100 /\ (y + 400 - 1) \div 100 = ((y - 1) \div 100) + 4
      /\ (y + 400 - 1) \div 400 = ((y - 1) \div 400) + 1
  OBVIOUS
<1>2. (y + 400) % 4 = y % 4 /\ (y + 400) % 100 = y % 100 /\ (y + 400) % 400 = y % 400
  OBVIOUS
<1> QED BY <1>1, <1>2 DEF DaysBeforeYear, LeapDay, IsLeap

(* A month has as many days as there are between its first day and the next first day *)
THEOREM MonthLength ==
  ASSUME NEW month \in Int
  PROVE  FirstDay(month) \in Int /\ FirstDay(month + 1) = FirstDay(month) + DaysIn(month)
<1> DEFINE y == Year(month)  m == month % 12  b == DaysBeforeYear(y)  l == LeapDay(y)
<1>1. y \in Int /\ m \in 0..11 /\ b \in Int /\ l \in 0..1 /\ DaysBeforeYear(y + 1) = b + 365 + l
  BY YearMonth, YearLength, DaysInRange
<1>2. FirstDay(month) = b + DaysBeforeMonth(m) + (IF m > 1 THEN l ELSE 0) - 719528
  BY DEF FirstDay
<1>3. DaysIn(month) = IF m = 1 THEN 28 + l ELSE IF m \in {3, 5, 8, 10} THEN 30 ELSE 31
  BY DEF DaysIn
<1>4. DaysBeforeMonth(m) \in Int
  BY <1>1 DEF DaysBeforeMonth
<1>5. m < 11 => DaysBeforeMonth(m + 1) = DaysBeforeMonth(m) + (IF m = 1 THEN 28 ELSE IF m \in {3, 5, 8, 10} THEN 30 ELSE 31)
  BY <1>1 DEF DaysBeforeMonth
<1>6. DaysBeforeMonth(0) = 0 /\ DaysBeforeMonth(11) = 334
  BY DEF DaysBeforeMonth
<1>7. CASE m < 11
  <2>1. FirstDay(month + 1) = b + DaysBeforeMonth(m + 1) + (IF m + 1 > 1 THEN l ELSE 0) - 719528
    BY <1>7, NextMonth DEF FirstDay
  <2> HIDE DEF m, b, l
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>7, <2>1
<1>8. CASE m = 11
  <2>1. FirstDay(month + 1) = DaysBeforeYear(y + 1) + DaysBeforeMonth(0) + 0 - 719528
    <3>1. Year(month + 1) = y + 1 /\ (month + 1) % 12 = 0
      BY <1>8, NextMonth
    <3>2. ~((month + 1) % 12 > 1)
      BY <3>1
    <3> QED BY <3>1, <3>2 DEF FirstDay
  <2> HIDE DEF m, b, l, y
  <2> QED BY <1>1, <1>2, <1>3, <1>4, <1>6, <1>8, <2>1
<1> QED BY <1>1, <1>7, <1>8

LEMMA MonthsInOrder ==
  \A k \in Nat : \A month \in Int : FirstDay(month) + DaysIn(month) <= FirstDay(month + 1 + k)
<1> DEFINE P(k) == \A month \in Int : FirstDay(month) + DaysIn(month) <= FirstDay(month + 1 + k)
<1>1. P(0)
  BY MonthLength, DaysInRange
<1>2. ASSUME NEW k \in Nat, P(k) PROVE P(k + 1)
  <2> SUFFICES ASSUME NEW month \in Int PROVE FirstDay(month) + DaysIn(month) <= FirstDay(month + 1 + (k + 1))
    OBVIOUS
  <2> DEFINE next == month + 1 + k
  <2>1. next \in Int /\ month + 1 + (k + 1) = next + 1
    OBVIOUS
  <2>2. FirstDay(month) + DaysIn(month) <= FirstDay(next)
    BY <1>2
  <2>3. /\ FirstDay(next + 1) = FirstDay(next) + DaysIn(next) /\ DaysIn(next) \in 28..31
        /\ FirstDay(next) \in Int /\ FirstDay(month) \in Int /\ DaysIn(month) \in 28..31
    BY <2>1, MonthLength, DaysInRange
  <2> HIDE DEF next
  <2> QED BY <2>1, <2>2, <2>3
<1> HIDE DEF P
<1>3. \A k \in Nat : P(k)
  BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

LEMMA DateFacts ==
  ASSUME NEW d, IsDate(d)
  PROVE  /\ d.month \in Int /\ d.day \in Int /\ 1 <= d.day /\ d.day <= DaysIn(d.month) /\ DaysIn(d.month) \in 28..31
         /\ DayNumber(d) \in Int /\ DayNumber(d) = FirstDay(d.month) + d.day - 1 /\ FirstDay(d.month) \in Int
<1>1. d.month \in Int
  BY DEF IsDate
<1>2. DaysIn(d.month) \in 28..31 /\ FirstDay(d.month) \in Int
  BY <1>1, DaysInRange, MonthLength
<1>3. d.day \in 1..DaysIn(d.month)
  BY DEF IsDate
<1> QED BY <1>1, <1>2, <1>3 DEF DayNumber

(* Dates are in the order of their numbers, so different dates have different numbers *)
THEOREM DatesInOrder ==
  ASSUME NEW a, IsDate(a), NEW b, IsDate(b)
  PROVE  /\ Before(a, b) <=> DayNumber(a) < DayNumber(b)
         /\ DayNumber(a) = DayNumber(b) <=> a.month = b.month /\ a.day = b.day
<1>1. ASSUME NEW c, IsDate(c), NEW d, IsDate(d), c.month < d.month PROVE DayNumber(c) < DayNumber(d)
  <2>1. d.month - c.month - 1 \in Nat /\ c.month + 1 + (d.month - c.month - 1) = d.month
    BY <1>1, DateFacts
  <2>2. FirstDay(c.month) + DaysIn(c.month) <= FirstDay(d.month)
    BY <1>1, <2>1, DateFacts, MonthsInOrder
  <2> QED BY <1>1, <2>2, DateFacts
<1>2. CASE a.month < b.month
  BY <1>1, <1>2, DateFacts DEF Before
<1>3. CASE b.month < a.month
  BY <1>1, <1>3, DateFacts DEF Before
<1>4. CASE a.month = b.month
  BY <1>4, DateFacts DEF Before
<1> QED BY <1>2, <1>3, <1>4, DateFacts

-----------------------------------------------------------------------------
LEMMA Clamped ==
  ASSUME NEW month \in Int, NEW day \in Int, 1 <= day
  PROVE  /\ IsDate(ClampTo(month, day)) /\ ClampTo(month, day).month = month
         /\ ClampTo(month, day).day = IF day < DaysIn(month) THEN day ELSE DaysIn(month)
         /\ ClampTo(month, day) = [month |-> month, day |-> IF day < DaysIn(month) THEN day ELSE DaysIn(month)]
<1>1. DaysIn(month) \in 28..31
  BY DaysInRange
<1>2. ClampTo(month, day) = [month |-> month, day |-> IF day < DaysIn(month) THEN day ELSE DaysIn(month)]
  BY DEF ClampTo, LastDay
<1> QED BY <1>1, <1>2 DEF IsDate

THEOREM AddMonthsMoves ==
  ASSUME NEW d, IsDate(d), NEW n \in Int
  PROVE  Moves(d, n, AddMonths(d, n))
<1>1. d.month \in Int /\ d.day \in Int /\ 1 <= d.day /\ d.month + n \in Int
  BY DateFacts
<1>2. DaysIn(d.month + n) \in 28..31
  BY <1>1, DaysInRange
<1> QED BY <1>1, <1>2, Clamped DEF Moves, AddMonths

(* A year is 12 months, with the 29th of February on the 28th in the other years *)
THEOREM YearsAreMonths ==
  ASSUME NEW d, IsDate(d), NEW n \in Int
  PROVE  AddYears(d, n) = AddMonths(d, 12 * n)
<1>1. d.month \in Int /\ d.month = 12 * Year(d.month) + (d.month % 12) /\ Year(d.month) \in Int /\ d.month % 12 \in Int
  BY DateFacts, YearMonth
<1>2. (Year(d.month) + n) * 12 + (d.month % 12) = d.month + 12 * n
  BY <1>1
<1> QED BY <1>2 DEF AddYears, AddMonths

(* Months in one step or in two are the same up to the 28th, and later days never come out later *)
THEOREM AddMonthsTwice ==
  ASSUME NEW d, IsDate(d), NEW n \in Int, NEW k \in Int
  PROVE  LET once == AddMonths(d, n + k)  twice == AddMonths(AddMonths(d, n), k) IN
         twice.month = once.month /\ twice.day <= once.day /\ (d.day <= 28 => twice = once)
<1> DEFINE first == AddMonths(d, n)
<1>1. d.month \in Int /\ d.day \in Int /\ 1 <= d.day /\ d.month + n \in Int /\ d.month + n + k \in Int
      /\ d.month + (n + k) = d.month + n + k
  BY DateFacts
<1>2. DaysIn(d.month + n) \in 28..31 /\ DaysIn(d.month + n + k) \in 28..31
  BY <1>1, DaysInRange
<1>3. first.month = d.month + n /\ first.day = (IF d.day < DaysIn(d.month + n) THEN d.day ELSE DaysIn(d.month + n))
  BY <1>1, Clamped DEF AddMonths
<1>4. first.day \in Int /\ 1 <= first.day /\ first.day <= d.day /\ (d.day <= 28 => first.day = d.day)
  BY <1>1, <1>2, <1>3
<1>5. AddMonths(first, k) = [month |-> d.month + n + k,
          day |-> IF first.day < DaysIn(d.month + n + k) THEN first.day ELSE DaysIn(d.month + n + k)]
  BY <1>1, <1>3, <1>4, Clamped DEF AddMonths
<1>6. AddMonths(d, n + k) = [month |-> d.month + n + k,
          day |-> IF d.day < DaysIn(d.month + n + k) THEN d.day ELSE DaysIn(d.month + n + k)]
  BY <1>1, Clamped DEF AddMonths
<1> HIDE DEF first
<1> QED BY <1>1, <1>2, <1>4, <1>5, <1>6 DEF first

(* Adding months keeps the order of dates *)
THEOREM AddMonthsInOrder ==
  ASSUME NEW a, IsDate(a), NEW b, IsDate(b), NEW n \in Int, DayNumber(a) <= DayNumber(b)
  PROVE  DayNumber(AddMonths(a, n)) <= DayNumber(AddMonths(b, n))
<1> DEFINE p == AddMonths(a, n)  q == AddMonths(b, n)
<1>1. a.month \in Int /\ b.month \in Int /\ a.day \in Int /\ b.day \in Int /\ 1 <= a.day /\ 1 <= b.day
  BY DateFacts
<1>2. ~Before(b, a)
  BY DatesInOrder, DateFacts
<1>3. IsDate(p) /\ IsDate(q) /\ p.month = a.month + n /\ q.month = b.month + n
      /\ p.day = (IF a.day < DaysIn(p.month) THEN a.day ELSE DaysIn(p.month))
      /\ q.day = (IF b.day < DaysIn(q.month) THEN b.day ELSE DaysIn(q.month))
  <2>1. a.month + n \in Int /\ b.month + n \in Int
    BY <1>1
  <2>2. /\ IsDate(p) /\ p.month = a.month + n
        /\ p.day = IF a.day < DaysIn(a.month + n) THEN a.day ELSE DaysIn(a.month + n)
    BY <1>1, <2>1, Clamped DEF AddMonths
  <2>3. /\ IsDate(q) /\ q.month = b.month + n
        /\ q.day = IF b.day < DaysIn(b.month + n) THEN b.day ELSE DaysIn(b.month + n)
    BY <1>1, <2>1, Clamped DEF AddMonths
  <2> HIDE DEF p, q
  <2> QED BY <2>2, <2>3
<1> HIDE DEF p, q
<1>4. DaysIn(p.month) \in 28..31 /\ DaysIn(q.month) \in 28..31
  BY <1>3, DateFacts
<1>5. ~Before(q, p)
  <2>1. CASE a.month < b.month
    BY <1>1, <1>3, <2>1 DEF Before
  <2>2. CASE a.month = b.month /\ a.day <= b.day
    <3>1. p.month = q.month /\ p.day <= q.day /\ p.day \in Int /\ q.day \in Int
      BY <1>1, <1>3, <1>4, <2>2
    <3> QED BY <1>1, <1>3, <3>1 DEF Before
  <2> QED BY <1>1, <1>2, <2>1, <2>2 DEF Before
<1>6. ~(DayNumber(q) < DayNumber(p)) /\ DayNumber(p) \in Int /\ DayNumber(q) \in Int
  BY <1>3, <1>5, DatesInOrder, DateFacts
<1> QED BY <1>6 DEF p, q

-----------------------------------------------------------------------------
LEMMA FirstIsDate ==
  ASSUME NEW month \in Int
  PROVE  IsDate(First(month)) /\ DayNumber(First(month)) = FirstDay(month) /\ First(month).month = month /\ First(month).day = 1
<1>1. DaysIn(month) \in 28..31 /\ FirstDay(month) \in Int
  BY DaysInRange, MonthLength
<1> QED BY <1>1 DEF First, IsDate, DayNumber

LEMMA LastIsDate ==
  ASSUME NEW month \in Int
  PROVE  /\ IsDate(LastDay(month)) /\ LastDay(month).month = month /\ LastDay(month).day = DaysIn(month)
         /\ DayNumber(LastDay(month)) + 1 = FirstDay(month + 1)
<1>1. DaysIn(month) \in 28..31 /\ FirstDay(month) \in Int /\ FirstDay(month + 1) = FirstDay(month) + DaysIn(month)
  BY DaysInRange, MonthLength
<1> QED BY <1>1 DEF LastDay, IsDate, DayNumber

(* A unit is the months from low up to and without high *)
LEMMA Unit ==
  ASSUME NEW d, IsDate(d), NEW unit \in Units
  PROVE  \E low, high \in Int :
           /\ low <= d.month /\ d.month < high /\ (unit = "year" => low % 12 = 0 /\ high % 12 = 0)
           /\ StartOf(d, unit) = First(low) /\ EndOf(d, unit) = LastDay(high - 1) /\ Following(d, unit) = First(high)
<1>1. d.month \in Int /\ d.month % 12 \in 0..11 /\ d.month = 12 * Year(d.month) + (d.month % 12) /\ Year(d.month) \in Int
  BY DateFacts, YearMonth
<1>2. CASE unit = "month"
  <2>1. (d.month + 1) - 1 = d.month
    BY <1>1
  <2>2. d.month + 1 \in Int /\ d.month <= d.month /\ d.month < d.month + 1 /\ unit # "year"
    BY <1>1, <1>2
  <2>3. StartOf(d, unit) = First(d.month) /\ EndOf(d, unit) = LastDay((d.month + 1) - 1) /\ Following(d, unit) = First(d.month + 1)
    BY <1>2, <2>1 DEF StartOf, EndOf, Following
  <2> QED BY <1>1, <2>2, <2>3
<1>3. CASE unit = "year"
  <2> DEFINE low == d.month - (d.month % 12)
  <2>1. low \in Int /\ low + 12 \in Int /\ low <= d.month /\ d.month < low + 12 /\ (low + 12) - 1 = low + 11
    BY <1>1
  <2>2. low = Year(d.month) * 12 + 0 /\ low + 12 = (Year(d.month) + 1) * 12 + 0
    BY <1>1
  <2>3. low % 12 = 0 /\ (low + 12) % 12 = 0
    BY <1>1, <2>2, MonthOf
  <2>4. StartOf(d, unit) = First(low) /\ EndOf(d, unit) = LastDay(low + 11) /\ Following(d, unit) = First(low + 12)
    BY <1>3 DEF StartOf, EndOf, Following
  <2> HIDE DEF low
  <2> QED BY <2>1, <2>3, <2>4
<1> QED BY <1>2, <1>3 DEF Units

THEOREM UnitsAreRight ==
  ASSUME NEW d, IsDate(d), NEW unit \in Units
  PROVE  /\ StartsUnit(StartOf(d, unit), unit) /\ ~Before(d, StartOf(d, unit))
         /\ StartsUnit(Following(d, unit), unit) /\ Before(d, Following(d, unit))
         /\ IsDate(EndOf(d, unit)) /\ ~Before(EndOf(d, unit), d)
         /\ DayNumber(EndOf(d, unit)) + 1 = DayNumber(Following(d, unit))
<1>1. PICK low, high \in Int :
           /\ low <= d.month /\ d.month < high /\ (unit = "year" => low % 12 = 0 /\ high % 12 = 0)
           /\ StartOf(d, unit) = First(low) /\ EndOf(d, unit) = LastDay(high - 1) /\ Following(d, unit) = First(high)
  BY Unit
<1>2. d.month \in Int /\ d.day \in Int /\ 1 <= d.day /\ d.day <= DaysIn(d.month) /\ DaysIn(d.month) \in 28..31
  BY DateFacts
<1>3. high - 1 \in Int /\ (high - 1) + 1 = high /\ d.month <= high - 1
  BY <1>1, <1>2
<1>4. StartsUnit(StartOf(d, unit), unit) /\ ~Before(d, StartOf(d, unit))
  BY <1>1, <1>2, FirstIsDate DEF StartsUnit, Before
<1>5. StartsUnit(Following(d, unit), unit) /\ Before(d, Following(d, unit))
  BY <1>1, <1>2, FirstIsDate DEF StartsUnit, Before
<1>6. IsDate(EndOf(d, unit)) /\ ~Before(EndOf(d, unit), d)
  BY <1>1, <1>2, <1>3, LastIsDate DEF Before
<1>7. DayNumber(EndOf(d, unit)) + 1 = DayNumber(Following(d, unit))
  BY <1>1, <1>3, LastIsDate, FirstIsDate
<1> QED BY <1>4, <1>5, <1>6, <1>7

THEOREM NearestUnit ==
  ASSUME NEW d, IsDate(d), NEW unit \in Units
  PROVE  LET n == DayNumber(d)  r == NearestOf(d, unit) IN
         /\ StartsUnit(r, unit)
         /\ \A other \in {StartOf(d, unit), Following(d, unit)} :
              Distance(n, DayNumber(r)) <= Distance(n, DayNumber(other))
<1> DEFINE s == StartOf(d, unit)  f == Following(d, unit)  n == DayNumber(d)  a == DayNumber(s)  b == DayNumber(f)
<1>1. IsDate(s) /\ IsDate(f) /\ IsDate(EndOf(d, unit)) /\ StartsUnit(s, unit) /\ StartsUnit(f, unit)
      /\ ~Before(d, s) /\ Before(d, f) /\ DayNumber(EndOf(d, unit)) + 1 = b
  BY UnitsAreRight DEF StartsUnit
<1>2. n \in Int /\ a \in Int /\ b \in Int /\ a <= n /\ n < b
  BY <1>1, DatesInOrder, DateFacts
<1>3. NearestOf(d, unit) = IF n - a < b - n THEN s ELSE f
  <2> DEFINE e == DayNumber(EndOf(d, unit)) + 1
  <2>1. NearestOf(d, unit) = IF n - a < e - n THEN s ELSE f
    BY DEF NearestOf
  <2>2. e = b
    BY <1>1
  <2> HIDE DEF e, a, b, n, s, f
  <2> QED BY <2>1, <2>2
<1> HIDE DEF a, b, n
<1>4. Distance(n, a) = n - a /\ Distance(n, b) = b - n
  BY <1>2 DEF Distance
<1>5. CASE n - a < b - n
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF a, b, n
<1>6. CASE ~(n - a < b - n)
  BY <1>1, <1>2, <1>3, <1>4, <1>6 DEF a, b, n
<1> QED BY <1>5, <1>6

THEOREM WeeksAreRight ==
  ASSUME NEW n \in Int, NEW first \in 0..6
  PROVE  /\ StartOfWeek(n, first) \in Int /\ EndOfWeek(n, first) = StartOfWeek(n, first) + 6
         /\ Weekday(StartOfWeek(n, first)) = first /\ StartOfWeek(n, first) <= n /\ n < StartOfWeek(n, first) + 7
         /\ Weekday(EndOfWeek(n, first) + 1) = first
         /\ Weekday(NearestWeek(n, first)) = first /\ Distance(n, NearestWeek(n, first)) <= 3
<1> DEFINE k == (((n + 4) % 7) - first + 7) % 7  s == n - k
<1>1. k \in 0..6 /\ (s + 4) % 7 = first /\ (s + 7 + 4) % 7 = first
  <2> DEFINE v == n + 4  q == v \div 7  w == v % 7  u == w - first + 7
  <2>1. v \in Int /\ v = q * 7 + w /\ q \in Int /\ w \in 0..6
    OBVIOUS
  <2>2. s + 4 = v - k
    OBVIOUS
  <2> HIDE DEF q, w
  <2>3. u \in 1..13 /\ k = (IF u < 7 THEN u ELSE u - 7)
    BY <2>1 DEF w
  <2>4. k \in 0..6 /\ (w - k = first \/ w - k = first - 7)
    BY <2>1, <2>3
  <2>5. \E i \in Int : s + 4 = i * 7 + first
    <3>1. s + 4 = q * 7 + first \/ s + 4 = (q - 1) * 7 + first
      <4> HIDE DEF k
      <4> QED BY <2>1, <2>2, <2>4
    <3> QED BY <2>1, <3>1
  <2>6. PICK i \in Int : s + 4 = i * 7 + first
    BY <2>5
  <2>7. s + 7 + 4 = (i + 1) * 7 + first
    <3>1. s \in Int
      BY <2>4
    <3> HIDE DEF s
    <3> QED BY <2>6, <3>1
  <2>8. \A j \in Int : (j * 7 + first) % 7 = first
    <3> SUFFICES ASSUME NEW j \in Int PROVE (j * 7 + first) % 7 = first
      OBVIOUS
    <3> DEFINE t == j * 7 + first
    <3>1. t \in Int /\ 7 \in Nat /\ 7 > 0 /\ 0..6 = 0..(7 - 1)
      OBVIOUS
    <3>2. t = j * 7 + first
      OBVIOUS
    <3> HIDE DEF t
    <3>3. t = (t \div 7) * 7 + (t % 7) /\ t \div 7 \in Int /\ t % 7 \in 0..(7 - 1)
      BY <3>1, DivMod
    <3>4. (t \div 7) * 7 + (t % 7) = j * 7 + first
      BY <3>2, <3>3
    <3>5. t % 7 = first
      BY <3>1, <3>3, <3>4, DivModUnique
    <3> QED BY <3>5 DEF t
  <2> QED BY <2>4, <2>6, <2>7, <2>8
<1>2. StartOfWeek(n, first) = s /\ EndOfWeek(n, first) = s + 6
  BY DEF StartOfWeek, EndOfWeek, Weekday
<1> HIDE DEF k
<1>3. s + 6 + 1 = s + 7 /\ s \in Int
  BY <1>1
<1>4. NearestWeek(n, first) = IF k < 7 - k THEN s ELSE s + 7
  BY <1>1, <1>2 DEF NearestWeek
<1>5. Distance(n, NearestWeek(n, first)) <= 3
  BY <1>1, <1>4 DEF Distance
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Weekday

-----------------------------------------------------------------------------
Good == AddMonthsIsRight /\ AddYearsIsRight /\ StartOfIsRight /\ EndOfIsRight /\ NearestIsRight /\ WeekIsRight
Made == call \in Calls /\ answer = Answer(call)
Inv == call = NoCall \/ Made

LEMMA SetsInt == Signed(Years) \subseteq Int /\ Signed(Amounts) \subseteq Int
  BY ConstantsNat DEF Signed

LEMMA DatesAreDates == \A d \in Dates : IsDate(d)
<1>1. \A k \in Months : k \in Int
  <2> SUFFICES ASSUME NEW k \in Months PROVE k \in Int
    OBVIOUS
  <2>1. PICK y \in Signed(Years) : k \in {y * 12 + m : m \in 0..11}
    BY DEF Months
  <2> QED BY <2>1, SetsInt
<1> SUFFICES ASSUME NEW d \in Dates PROVE IsDate(d)
  OBVIOUS
<1>3. d \in [month : Months, day : 1..31] /\ d.day <= DaysIn(d.month)
  BY DEF Dates
<1>4. d.month \in Int /\ d.day \in 1..31
  BY <1>1, <1>3
<1>5. DaysIn(d.month) \in 28..31
  BY <1>4, DaysInRange
<1> QED BY <1>3, <1>4, <1>5 DEF IsDate

LEMMA MadeGood == Made => Good
<1> SUFFICES ASSUME Made PROVE Good
  OBVIOUS
<1>1. call.date \in Dates
  BY DEF Made, Calls
<1>2. IsDate(call.date)
  BY <1>1, DatesAreDates
<1>3. call.op \in {"addMonths", "addYears"} => call.amount \in Int /\ 12 * call.amount \in Int
  <2>1. call.op \in {"addMonths", "addYears"} => call.amount \in Signed(Amounts)
    BY DEF Made, Calls
  <2> QED BY <2>1, SetsInt
<1>4. AddMonthsIsRight
  BY <1>2, <1>3, AddMonthsMoves DEF AddMonthsIsRight, Made, Answer
<1>5. AddYearsIsRight
  BY <1>2, <1>3, AddMonthsMoves, YearsAreMonths DEF AddYearsIsRight, Made, Answer
<1>6. call.op \in {"startOf", "endOf", "nearest"} => call.unit \in Units
  BY DEF Made, Calls
<1>7. StartOfIsRight
  BY <1>2, <1>6, UnitsAreRight DEF StartOfIsRight, Made, Answer
<1>8. EndOfIsRight
  BY <1>2, <1>6, UnitsAreRight DEF EndOfIsRight, Made, Answer
<1>9. NearestIsRight
  BY <1>2, <1>6, NearestUnit DEF NearestIsRight, Made, Answer
<1>10. call.op \in {"startOfWeek", "endOfWeek", "nearestWeek"} => call.first \in 0..6
  BY DEF Made, Calls
<1>11. DayNumber(call.date) \in Int
  BY <1>2, DateFacts
<1>12. ASSUME call.op = "startOfWeek" PROVE answer.number = StartOfWeek(DayNumber(call.date), call.first)
  BY <1>12 DEF Made, Answer
<1>13. ASSUME call.op = "endOfWeek" PROVE answer.number = EndOfWeek(DayNumber(call.date), call.first)
  BY <1>13 DEF Made, Answer
<1>14. ASSUME call.op = "nearestWeek" PROVE answer.number = NearestWeek(DayNumber(call.date), call.first)
  BY <1>14 DEF Made, Answer
<1>15. WeekIsRight
  BY <1>10, <1>11, <1>12, <1>13, <1>14, WeeksAreRight DEF WeekIsRight
<1> QED BY <1>4, <1>5, <1>7, <1>8, <1>9, <1>15 DEF Good

THEOREM Safe == Spec => []Good
<1>1. Init => Inv
  BY DEF Init, Inv
<1>2. Inv /\ [Next]_<<call, answer>> => Inv'
  BY DEF Inv, Made, Next, Answer
<1>3. Inv => Good
  <2>1. call = NoCall => call.op = "none"
    BY DEF NoCall
  <2>2. call = NoCall => Good
    BY <2>1 DEF Good, AddMonthsIsRight, AddYearsIsRight, StartOfIsRight, EndOfIsRight, NearestIsRight, WeekIsRight
  <2> QED BY <2>2, MadeGood DEF Inv
<1> QED BY <1>1, <1>2, <1>3, PTL DEF Spec
=============================================================================
