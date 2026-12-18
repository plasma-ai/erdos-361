module

public import Erdos361.UpperBound.General.HalfWord
import Erdos361.UpperBound.Anchors.A9.Anchor
import Mathlib.Tactic.Linarith

/-! # The fourfold window rate on multiples of sixty -/

@[expose] public section

open Filter

namespace Erdos361.A10

/-- A quotient order that can miss a target divisible by sixty has order at least seven. -/
theorem seven_le_of_not_dvd_sixty {e : ℕ} (he : 0 < e) (hno : ¬ e ∣ 60) : 7 ≤ e := by
  by_contra! h
  exact hno (A9.dvd_sixty he (by omega))

/-- The fourfold budget bounds the mass in a window by two sevenths of its period.
This applies to every actual period, including the least positive member. -/
theorem fourfold_window {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y t : ℝ} {y : ℕ → ℕ} (hP : StandingProfile l S P a) (hy : IsActualPeriod l S y Y)
    (h60 : ∀ᶠ n in l, 60 ∣ n) (ht : 0 ≤ t) (hbudget : 4 * t ≤ 1 + Y) :
    windowMass P Y t ≤ 2 * Y / 7 := by
  have hcap : ∀ᶠ n in l, ∀ e : ℕ, 0 < e → e ∣ y n → ¬ e ∣ n →
      (halfWordRankCap e 2 (halfWordFixedPointCorrection e n) : ℝ) / e ≤ 4 / 7 := by
    filter_upwards [h60] with n hn
    intro e he _ hen
    have he₇ := seven_le_of_not_dvd_sixty he fun h => hen (h.trans hn)
    have heven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
    have hNat : 7 * halfWordRankCap e 2 (halfWordFixedPointCorrection e n) ≤ 4 * e := by
      by_cases hodd : Odd e
      · simp only [halfWordRankCap, halfWordFixedPointCorrection, ite_eq_left hodd]
        omega
      · simp only [halfWordRankCap, halfWordFixedPointCorrection, ite_eq_right hodd, ite_eq_left heven]
        omega
    have hReal : 7 * (halfWordRankCap e 2 (halfWordFixedPointCorrection e n) : ℝ) ≤ 4 * e := by
      exact_mod_cast hNat
    rw [div_le_iff₀ (Nat.cast_pos.mpr he)]
    linarith
  have h := windowMass_pair_le_of_halfWordCaps (m := 1) hP hy (by decide) ht le_rfl
    (by norm_num only [Nat.cast_one]; linarith) hcap
  linarith

end Erdos361.A10
