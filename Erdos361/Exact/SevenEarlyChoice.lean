module

public import Erdos361.Exact.SevenEarlyTiny
import Erdos361.Exact.SevenEarlyCover
import Erdos361.Exact.SevenEarlyLev
import Erdos361.Exact.SevenEarlyWindows
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # The two periods and their overlap with the earlier order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The previous ramp has the same slope, even in the extension
to one sixth. Subtracting the two masses gives the full pair rate. -/
theorem seven_early_overlap (D : SevenEarlyData U S P a s) {y : ℝ}
    (hl : 1 / 6 ≤ y) (hu : y ≤ 37 / 150) : P y ≤ (2 * y - 1 / 6) / 7 := by
  rcases le_total y a with h | h
  · rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale y h]
    linarith
  rcases le_total y (5 / 24) with h' | h'
  · exact (anchorA9 hl h').profile_le D.hP (D.hd.and D.hx) D.ha h
  · exact (Row15.scaled_all (by linarith) hu).profile_le D.hP (D.hd.and D.hx) D.ha h

/-- At positive scales split the chosen multiple of the minimum
as evenly as possible. The tiny-scale argument also covers scale zero. -/
theorem seven_early_periods (D : SevenEarlyData U S P a s) (ha : a ≤ 101 / 1000) :
    ∃ y w : ℕ → ℕ, ∃ u v : ℝ, IsActualPeriod U S y u ∧ IsActualPeriod U S w v ∧
      a ≤ u ∧ u ≤ v ∧ u + v ≤ s ∧ 4 * s - 1 ≤ u + v + u ∧
      ((1 / 6 ≤ s - (u + v) ∧ s - (u + v) ≤ 37 / 150) ∨
        (4 * s - 1 ≤ u + v + u / 2 + 3 * a / 4 ∧ (27 / 100 ≤ s ∨ 1 / 25 ≤ a) ∧
          SevenEarlyTests s a (s - (u + v)) ((2 * s - 1 / 6) / 7 - 151 / 600 * (u + v)))) := by
  rcases le_or_gt a (1 / 100) with ht | ht
  · exact seven_early_tiny D ht
  have ha₀ : 0 < a := by linarith
  have hd : a < 99 / 1000 ∨ 5 / 18 ≤ s := by
    rcases lt_or_ge a (99 / 1000) with h | h
    · exact Or.inl h
    · exact Or.inr (seven_early_lev D h (by linarith)).1
  obtain ⟨k, hk, hs, hb, h⟩ := seven_early_cover D.hl D.hu ha₀ ha hd
  have hu : 0 < k / 2 := by omega
  have hv : 0 < k - k / 2 := by omega
  have hu' : (1 : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast (show 1 ≤ k / 2 from hu)
  have hv' : ((k / 2 : ℕ) : ℝ) ≤ (k - k / 2 : ℕ) :=
    by exact_mod_cast (show k / 2 ≤ k - k / 2 by omega)
  have hsum : ((k / 2 : ℕ) : ℝ) + (k - k / 2 : ℕ) = k :=
    by exact_mod_cast (show k / 2 + (k - k / 2) = k by omega)
  refine ⟨_, _, _, _, seven_early_period D ha₀ hu, seven_early_period D ha₀ hv,
    le_mul_of_one_le_left ha₀.le hu', mul_le_mul_of_nonneg_right hv' ha₀.le, ?_⟩
  rw [← add_mul, hsum]
  exact ⟨hs, hb, h⟩

end Erdos361.Reciprocal
