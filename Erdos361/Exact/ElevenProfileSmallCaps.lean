module

public import Erdos361.Exact.ElevenProfileSmallDefs
import Erdos361.Exact.ElevenProfileSmallCore
import Erdos361.UpperBound.Rows.Row20.SmallTripledCaps
import Erdos361.UpperBound.Rows.Row20.SmallTripledFinite
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.Certificates.T6TripledWidths.SearchPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tripled comparisons at equality for the cutoff 3/10

The width tables apply unchanged at orders 13, 17, 23, 26 and 29.
At order 11 a positive loss of multiples excludes the second core.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row20 Row20.TripledPrime
open Erdos361.Certificates.T6TripledWidths Erdos361.Certificates.T6SmallTripled

/-- On the tiny minimum scales the rate `13/34` holds for the actual saturated quotients at
three tenths, including at zero limiting scale. -/
theorem eleven_profile_small_caps_tiny :
    ElevenSmallTripledCapsAt .tiny 0 (1 / 135) := by
  intro U S P a hP hclass hm hloss hexA hlo hhi η hη
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((0 : ℚ) : ℝ) ≤ a := by simpa using hlo
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.tiny.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => eleven_profile_small_core_false hP (hhi.trans_lt (by norm_num))
      (by norm_num) hmin hm hloss hexA hcard hzero hmiss hb htails
  have h13 := table_finite (e := 13) (k := 3) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks13 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch13_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h17 := table_finite (e := 17) (k := 5) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks17 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch17_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h23 := table_finite (e := 23) (k := 7) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks23 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch23_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h26 := table_finite (e := 26) (k := 8) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks26 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [2]) (by decide +kernel) (by simpa using coreSearch26_2) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  filter_upwards [h11, h13, h17, h23, h26] with n h11 h13 h17 h23 h26
  intro t u _ _ hbud e he h8 h18 hQ X Y hcard hslots
  have hle : ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) u).card ≤ SmallTripledRate.tiny.value * leastPositive (S n) := by
    simp only [SmallTripledRate.orders, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h8 rfl).elim
    · exact h11 t u hbud hQ hcard hslots
    · exact h13 t u hbud hQ hcard hslots
    · exact h17 t u hbud hQ hcard hslots
    · exact (h18 rfl).elim
    · exact h23 t u hbud hQ hcard hslots
    · exact h26 t u hbud hQ hcard hslots
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- On the small minimum scales the rate `3/8` holds for the actual saturated quotients at
three tenths. -/
theorem eleven_profile_small_caps_small :
    ElevenSmallTripledCapsAt .small (1 / 135) shortStart := by
  intro U S P a hP hclass hm hloss hexA hlo hhi η hη
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((1 / 135 : ℚ) : ℝ) ≤ a := by push_cast; exact hlo
  have hc : shortStart < 1 / 30 := by norm_num [shortStart]
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.small.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => eleven_profile_small_core_false hP (hhi.trans_lt hc)
      (by norm_num [shortStart]) hmin hm hloss hexA hcard hzero hmiss hb htails
  have h13 := table_finite (e := 13) (k := 3) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks13 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch13_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h17 := table_finite (e := 17) (k := 5) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks17 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch17_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h23 := table_finite (e := 23) (k := 7) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks23 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch23_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h26 := table_finite (e := 26) (k := 8) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks26 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [2]) (by decide +kernel) (by simpa using coreSearch26_2) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h29 := table_finite (e := 29) (k := 9) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks29 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch29_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  filter_upwards [h11, h13, h17, h23, h26, h29] with n h11 h13 h17 h23 h26 h29
  intro t u _ _ hbud e he h8 h18 hQ X Y hcard hslots
  have hle : ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) u).card ≤ SmallTripledRate.small.value * leastPositive (S n) := by
    simp only [SmallTripledRate.orders, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h8 rfl).elim
    · exact h11 t u hbud hQ hcard hslots
    · exact h13 t u hbud hQ hcard hslots
    · exact h17 t u hbud hQ hcard hslots
    · exact (h18 rfl).elim
    · exact h23 t u hbud hQ hcard hslots
    · exact h26 t u hbud hQ hcard hslots
    · exact h29 t u hbud hQ hcard hslots
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end Erdos361.Reciprocal
