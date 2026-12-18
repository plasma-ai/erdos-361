module

public import Erdos361.UpperBound.Rows.Row20.SmallTripledPhysical
import Erdos361.Exact.ElevenSideLeftSmallCore
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.SmallTripledEight
import Erdos361.UpperBound.Rows.Row20.SmallTripledEighteen
import Erdos361.UpperBound.Rows.Row20.SmallTripledCaps
import Erdos361.UpperBound.Rows.Row20.SmallTripledFinite
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.Certificates.T6TripledWidths.SearchPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tripled window bounds for positive small scales on the order-eleven ramp

The width tables and the two geometric comparisons bound each actual
quotient. The resulting rates hold for the finite windows themselves.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open A15 Row20 Row20.TripledPrime
open Erdos361.Certificates.T6TripledWidths Erdos361.Certificates.T6SmallTripled

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The rate is measured in units of the least positive element. -/
def ElevenLeftWindows (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (r : ℝ) : Prop :=
  ∀ᶠ n : ℕ in U, ∀ t u : ℕ, t ≤ ⌊anchor * n⌋₊ → u ≤ ⌊anchor * n⌋₊ →
    3 * (t + u) + 1 ≤ n + leastPositive (S n) →
    ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
      ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤ r * leastPositive (S n)

private theorem windows_of_quotients (rate : SmallTripledRate) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hexA : benchmark < P anchor) (haU : a ≤ shortStart)
    (hcap : ∀ᶠ n : ℕ in U, ∀ t u : ℕ, t ≤ u → u ≤ ⌊anchor * n⌋₊ →
      3 * (t + u) + 1 ≤ n + leastPositive (S n) → ∀ e ∈ rate.orders, e ≠ 8 → e ≠ 18 →
        ActualTripledQuotient (S n) n (leastPositive (S n)) e t u →
        let X := (rowResidues (S n) (leastPositive (S n)) t).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        let Y := (rowResidues (S n) (leastPositive (S n)) u).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
        ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
          ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤
          rate.value * leastPositive (S n)) :
    ElevenLeftWindows U S rate.value := by
  filter_upwards [hcap, hclass, hP.omits,
    finiteSmallTripledEight hP hclass (haU.trans (by norm_num [shortStart, highStart])) hexA,
    finiteSmallTripledEighteen hP hclass haU hexA] with n hn hc hno h8 h18
  have hordered (t u : ℕ) (htu : t ≤ u) (hu : u ≤ ⌊anchor * n⌋₊)
      (hb : 3 * (t + u) + 1 ≤ n + leastPositive (S n)) :
      ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤ rate.value * leastPositive (S n) := by
    by_contra! hv
    let y := leastPositive (S n)
    let k := (rowResidues (S n) y t).card + (rowResidues (S n) y u).card
    have hstrict : rate.numerator * y < rate.denominator * k := by
      change rate.value * y < ((rowResidues (S n) y t).card : ℝ) +
        (rowResidues (S n) y u).card at hv
      cases rate
      · have hh : (13 : ℝ) * y < 34 * k := by
          norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hv
          dsimp [k]
          push_cast
          linarith only [hv]
        exact_mod_cast hh
      · have hh : (3 : ℝ) * y < 8 * k := by
          norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hv
          dsimp [k]
          push_cast
          linarith only [hv]
        exact_mod_cast hh
    obtain ⟨e, he, hQ, hR, hK⟩ := exists_smallTripledQuotient rate hno hc.1
      (Row2.leastPositive_mem hc.2) hc.2 hb hstrict
    by_cases horder : e = 8
    · subst e
      have h := h8 t u htu hu hb hQ (hK.trans (congrArg (· + 1) hR))
      have hrate : (4 / 11 : ℝ) ≤ rate.value := by
        cases rate <;> norm_num [SmallTripledRate.value, SmallTripledRate.numerator,
          SmallTripledRate.denominator]
      exact hv.not_ge (h.trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
    · by_cases horder₁₈ : e = 18
      · subst e
        have h := h18 t u hb hQ hR (hK.trans (congrArg (· + 1) hR))
        have hrate : (3 / 8 : ℝ) ≤ rate.value := by
          cases rate <;> norm_num [SmallTripledRate.value, SmallTripledRate.numerator,
            SmallTripledRate.denominator]
        exact hv.not_ge (h.trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
      · exact hv.not_ge (hn t u htu hu hb e he horder horder₁₈ hQ hR hK)
  intro t u ht hu hb
  rcases le_total t u with h | h
  · exact hordered t u h hu hb
  · simpa only [add_comm] using hordered u t h ht (by simpa only [add_comm] using hb)

/-- At or below `1/135`, the finite reversals use the rate `13/34`. -/
theorem eleven_side_left_caps_tiny (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : left ≤ s) (hr : s ≤ right) (hm : P s = ramp s) (hexA : benchmark < P anchor)
    (ha : 0 < a) (hhi : a ≤ 1 / 135) :
    ElevenLeftWindows U S (13 / 34) := by
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((0 : ℚ) : ℝ) ≤ a := by simpa using ha.le
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.tiny.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => eleven_side_left_small_core_false hP hl hr (hhi.trans_lt (by norm_num))
      (by norm_num) hmin ha hm hexA hcard hzero hmiss hb htails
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
  have hrate : SmallTripledRate.tiny.value = 13 / 34 := by
    norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator]
  rw [← hrate]
  apply windows_of_quotients .tiny hP hclass hexA (hhi.trans (by norm_num [shortStart]))
  filter_upwards [h11, h13, h17, h23, h26] with n h11 h13 h17 h23 h26
  intro t u _ _ hbud e he h8 h18 hQ X Y hcard hslots
  simp only [SmallTripledRate.orders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h8 rfl).elim
  · exact h11 t u hbud hQ hcard hslots
  · exact h13 t u hbud hQ hcard hslots
  · exact h17 t u hbud hQ hcard hslots
  · exact (h18 rfl).elim
  · exact h23 t u hbud hQ hcard hslots
  · exact h26 t u hbud hQ hcard hslots

/-- Above `1/135`, the checked widths give the mesh rate. -/
theorem eleven_side_left_caps_small (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : left ≤ s) (hr : s ≤ right) (hm : P s = ramp s) (hexA : benchmark < P anchor)
    (ha : 0 < a) (hlo : 1 / 135 ≤ a) (hhi : a ≤ shortStart) :
    ElevenLeftWindows U S (3 / 8) := by
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((1 / 135 : ℚ) : ℝ) ≤ a := by push_cast; exact hlo
  have hc : shortStart < 1 / 30 := by norm_num [shortStart]
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.small.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => eleven_side_left_small_core_false hP hl hr (hhi.trans_lt hc)
      (by norm_num [shortStart]) hmin ha hm hexA hcard hzero hmiss hb htails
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
  have hrate : SmallTripledRate.small.value = 3 / 8 := by
    norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator]
  rw [← hrate]
  apply windows_of_quotients .small hP hclass hexA hhi
  filter_upwards [h11, h13, h17, h23, h26, h29] with n h11 h13 h17 h23 h26 h29
  intro t u _ _ hbud e he h8 h18 hQ X Y hcard hslots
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

end Erdos361.Reciprocal
