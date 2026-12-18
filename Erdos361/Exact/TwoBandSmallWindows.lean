module

public import Erdos361.Exact.TwoBandTerminal
public import Erdos361.Exact.ElevenSideLeftSmallCaps
import Erdos361.Exact.TwoBandTerminalBounds
import Erdos361.Exact.TwoBandSmallCoresEleven
import Erdos361.Exact.TwoBandSmallCoresEighteen
import Erdos361.Exact.TwoBandSmallEight
import Erdos361.Exact.TwoBandSmallTablesFinite
import all Erdos361.Exact.ElevenSideLeftSmall
import Erdos361.UpperBound.Rows.Row20.SmallTripledPhysical
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.SmallTripledCaps
import Erdos361.UpperBound.Rows.Row20.SmallTripledFinite
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.Certificates.T6TripledWidths.SearchPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite tripled pairs for positive small minima on the two plateaus

The strict table and residue estimates exclude the exceptional
quotients even at equality. The rates therefore apply to all
budgeted integer windows through the later endpoint.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open A15 Row20 Row20.TripledPrime
open Erdos361.Certificates.T6TripledWidths Erdos361.Certificates.T6SmallTripled

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a B : ℝ}

private theorem two_band_windows_of_quotients (rate : SmallTripledRate) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hexA : benchmark ≤ P anchor) (haU : a ≤ shortStart)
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
    two_band_finite_eight hP hclass (haU.trans (by norm_num [shortStart, highStart])) hexA,
    two_band_finite_eighteen hP hclass haU hexA] with n hn hc hno h8 h18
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
theorem two_band_tiny_windows (D : TwoBandTerminal U S P a B)
    (ha : 0 < a) (hhi : a ≤ 1 / 135) :
    ElevenLeftWindows U S (13 / 34) := by
  have hP := D.hP
  have hclass := D.hS
  have hexA : benchmark ≤ P anchor := D.later
  have hB : B = left ∨ ∀ᶠ n in U, 11 ∣ n := D.hB.imp And.left And.right
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((0 : ℚ) : ℝ) ≤ a := by simpa using ha.le
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.tiny.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => two_band_small_core_false hP ha (hhi.trans_lt (by norm_num))
      (by norm_num) hmin hB D.hm.ge hexA hcard hzero hmiss hb htails
  have h13 := table_finite_le (e := 13) (k := 3) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks13 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch13_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h17 := table_finite_le (e := 17) (k := 5) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks17 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch17_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h23 := table_finite_le (e := 23) (k := 7) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks23 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch23_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h26 := table_finite_le (e := 26) (k := 8) (θ := SmallTripledRate.tiny.value) hP hclass hF le_rfl hhi
    tinyTables_ok (keys_of_all tiny_keys (by decide)) tiny_checks26 tinyHeight_cast (by norm_num) (by norm_num) rfl
    (reps := [2]) (by decide +kernel) (by simpa using coreSearch26_2) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have hrate : SmallTripledRate.tiny.value = 13 / 34 := by
    norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator]
  rw [← hrate]
  apply two_band_windows_of_quotients .tiny hP hclass hexA (hhi.trans (by norm_num [shortStart]))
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
theorem two_band_small_windows (D : TwoBandTerminal U S P a B)
    (ha : 0 < a) (hlo : 1 / 135 ≤ a) (hhi : a ≤ shortStart) :
    ∀ u v : ℝ, 0 ≤ u → u ≤ anchor → 0 ≤ v → v ≤ anchor → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 3 * a / 8 := by
  refine mesh_tripled ?_ D.hP D.hS ha
  have hP := D.hP
  have hclass := D.hS
  have hexA : benchmark ≤ P anchor := D.later
  have hB : B = left ∨ ∀ᶠ n in U, 11 ∣ n := D.hB.imp And.left And.right
  have hmin := hclass.mono fun _ h => h.2
  have hF : ((1 / 135 : ℚ) : ℝ) ≤ a := by push_cast; exact hlo
  have hc : shortStart < 1 / 30 := by norm_num [shortStart]
  have h11 := finiteSmallTripled_of_core (e := 11) (θ := SmallTripledRate.small.value) (by norm_num) hP hclass
    hhi (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
    fun hcard hzero hmiss _ hb htails => two_band_small_core_false hP ha (hhi.trans_lt hc)
      (by norm_num [shortStart]) hmin hB D.hm.ge hexA hcard hzero hmiss hb htails
  have h13 := table_finite_le (e := 13) (k := 3) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks13 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch13_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h17 := table_finite_le (e := 17) (k := 5) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks17 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch17_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h23 := table_finite_le (e := 23) (k := 7) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks23 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch23_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h26 := table_finite_le (e := 26) (k := 8) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks26 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [2]) (by decide +kernel) (by simpa using coreSearch26_2) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have h29 := table_finite_le (e := 29) (k := 9) (θ := SmallTripledRate.small.value) hP hclass hF (by norm_num) hhi
    smallTables_ok (keys_of_all small_keys (by decide)) small_checks29 smallHeight_cast (by norm_num [shortStart]) hc rfl
    (reps := [1]) (by decide +kernel) (by simpa using coreSearch29_1) hexA
    (by norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator])
  have hrate : SmallTripledRate.small.value = 3 / 8 := by
    norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator]
  rw [← hrate]
  apply two_band_windows_of_quotients .small hP hclass hexA hhi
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
