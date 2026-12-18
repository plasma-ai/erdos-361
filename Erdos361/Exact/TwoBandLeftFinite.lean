module

public import Erdos361.Exact.TwoBandLeftDensity
public import Erdos361.Exact.TwoBandFinite
import Erdos361.Exact.TwoBandLow
import Erdos361.Exact.TwoBandReflected
import Erdos361.Exact.FirstPlateauFinite
import Erdos361.Exact.OuterPairs

/-! # Comparing the order-four interval and the two bands at 79/280 -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

noncomputable def twoBandLeftLow (s : ℝ) (N n : ℕ) : ℕ :=
  if s = 79 / 280 then max (twoBandLow N n) (n / 20 + 4) else twoBandLow N n

noncomputable def twoBandLeftHigh (s : ℝ) (N n : ℕ) : ℕ :=
  if s = 79 / 280 then max (twoBandHigh N n) (n / 2 - N + n / 20 + 1) else twoBandHigh N n

/-- For moving cutoffs the competitors at 79/280 must be compared
separately in the two columns. -/
theorem two_band_left_finite {s : ℝ} {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 282 * n ≤ 1000 * N) (hu : 1000 * N ≤ 300 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n →
      3 * (n / 7 - n / 8) ≤ A.card + (2 * (n / 7) - N) → TwoBandLeftDense s n A) :
    intervalMaximumSize N n = twoBandLeftLow s N n ∧
      intervalMaximumSize (n - N - 1) n = twoBandLeftHigh s N n := by
  by_cases hs : s = 79 / 280
  case neg =>
    simp only [twoBandLeftLow, twoBandLeftHigh, ite_eq_right hs]
    exact two_band_finite hd hn hl hu fun A hA ha hh =>
      (hc A hA ha hh).resolve_right fun h => hs h.1
  simp only [twoBandLeftLow, twoBandLeftHigh, ite_eq_left hs]
  have hbase : 3 * (n / 7 - n / 8) ≤ (3 * n + 55) / 56 + 1 := by
    obtain ⟨w, rfl⟩ := hd
    omega
  have hn' : 10 ^ 12 ≤ n := by omega
  have hl' : n / 4 ≤ N := by omega
  have hu' : 10 * N ≤ 3 * n := by omega
  obtain ⟨h₁, h₂⟩ := first_plateau_lower (by omega) hn' hl' hu'
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) (max_le (two_band_low_lower hd hn hl hu) h₁)
    intro A hA ha
    by_contra! h
    have hw := (le_max_left _ _).trans h.le
    rcases hc A hA ha (by simp only [twoBandLow] at hw; split_ifs at hw <;> omega) with
      hh | ⟨_, hh⟩
    · exact h.not_ge (le_max_of_le_left (two_band_low_upper hd hn hl hu hA ha hh))
    · exact h.not_ge (le_max_of_le_right (first_plateau_low_upper (by omega) hn' hl' hu' hA ha hh))
  · refine le_antisymm (intervalMaximumSize_le ?_) (max_le (two_band_high_lower hd hn hl hu) h₂)
    intro A hA ha
    by_contra! h
    have hw := (le_max_left _ _).trans h.le
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hsub (T : Finset ℕ) : (T \ A).card ≤ (T \ (A ∩ Icc 1 N)).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
    rcases hc _ inter_subset_right hav (by unfold twoBandHigh at hw; omega) with hh | ⟨_, hh⟩
    · exact h.not_ge (le_max_of_le_left (two_band_high_upper hd hn hl hu hA ha
        ((Nat.mul_le_mul_left _ (hsub _)).trans hh)))
    · exact h.not_ge (le_max_of_le_right (first_plateau_high_upper (by omega) hn' hl' hu' hA ha
        ((Nat.mul_le_mul_left _ (hsub _)).trans hh)))

end Erdos361.Reciprocal
