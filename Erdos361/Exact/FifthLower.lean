module

public import Erdos361.Exact.FifthIntervals
import Erdos361.Exact.FifthLow
import Erdos361.Exact.FifthHighEleven
import Erdos361.Exact.FifthHighThirteen

/-!
# Lower bounds throughout the fifth band on multiples of 420

Both interval witnesses work on either side of the join. Keeping
both in the maximum also covers integer cutoffs that approach the
join at a rate depending on the target.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The two progressions modulo eleven. -/
def fifthEleven (N n : ℕ) : ℕ :=
  N / 11 + ((N + n) / 11 - n / 10)

/-- The three progressions modulo thirteen. -/
def fifthThirteen (N n : ℕ) : ℕ :=
  N / 13 + (N - n / 12) / 13 + (N - 2 * (n / 12)) / 13

/-- The maximum of the available prefix counts. -/
def fifthLow (N n : ℕ) : ℕ :=
  max (max (N - n / 6 + 3 + triangularInverse (n - 5 * N + 9)) (n / 42 + 7))
    (max (if 8 ∣ n then 0 else N / 8 + 6)
      (max (if 11 ∣ n then 0 else fifthEleven N n + 5)
        (if 13 ∣ n then 0 else fifthThirteen N n + 4)))

/-- The reflected count uses the integer prefix through N. -/
def fifthHigh (N n : ℕ) : ℕ :=
  max (max (n / 2 - n / 6 + 1) (n / 2 - N + n / 42 + 1))
    (max (if 8 ∣ n then 0 else n / 2 - N + N / 8)
      (max (if 11 ∣ n then 0 else n / 2 - N + fifthEleven N n + 1)
        (if 13 ∣ n then 0 else n / 2 - N + fifthThirteen N n + 1)))

/-- Every row of both maxima has a witness with no local shape
assumption on an extremal set. -/
theorem fifth_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) :
    fifthLow N n ≤ intervalMaximumSize N n ∧
    fifthHigh N n ≤ intervalMaximumSize (n - N - 1) n := by
  have ha := fifth_active_lower hd (by omega : n / 6 < N) (by omega)
  have hp := fifth_plateau_lower hd hn (by omega : n / 6 ≤ N) (by omega)
  have h8 (h : ¬ 8 ∣ n) := fifth_eight_lower h hn (by omega : n / 6 ≤ N) (by omega)
  constructor
  · unfold fifthLow
    refine max_le (max_le ha.1 hp.1) (max_le ?_ (max_le ?_ ?_))
    · split
      · exact Nat.zero_le _
      · exact (h8 ‹_›).1
    · split
      · exact Nat.zero_le _
      · exact fifth_eleven_lower hd ‹_› hn hl hu
    · split
      · exact Nat.zero_le _
      · exact fifth_thirteen_lower hd ‹_› hn hl hu
  · unfold fifthHigh
    refine max_le (max_le ha.2 hp.2) (max_le ?_ (max_le ?_ ?_))
    · split
      · exact Nat.zero_le _
      · exact (h8 ‹_›).2
    · split
      · exact Nat.zero_le _
      · exact fifth_eleven_lower_high hd ‹_› hn hl hu
    · split
      · exact Nat.zero_le _
      · exact fifth_thirteen_lower_high hd ‹_› hn hl hu

end Erdos361.Reciprocal
