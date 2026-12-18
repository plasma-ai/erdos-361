module

public import Erdos361.Certificates.Ranks.Sound
import Erdos361.Certificates.Row17Ranks.Cover
import Erdos361.UpperBound.Rows.Row17.RankTail

/-! # The higher-order rank bound for Row 17 -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Row17

/-- The central seven-ramp benchmark bounds ranked profiles of odd quotient order at least
eleven when the target is a multiple of sixty. -/
theorem rank_bound {e m : ℕ} {s P : ℝ} {z : ℕ → ℝ} (he : 11 ≤ e) (hodd : Odd e)
    (hno : ¬ e ∣ 60) (hm : m ≤ (e - 1) / 2) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hz : Certificates.Ranks.RankCosts 60 e m (13 / 24) z)
    (hpack : (e : ℝ) * P ≤ (m + 1 : ℝ) * s - ∑ j ∈ Finset.Icc 1 m, z j) :
    P ≤ (3 * s - 1 / 2) / 7 := by
  by_cases h : e ≤ 499
  · exact Certificates.Row17Ranks.finite_bound he h hodd hno hm hs₀ hs₁ hz hpack
  · obtain ⟨k, hk⟩ := hodd
    exact rank_tail_bound (by omega) ⟨k, hk⟩ hm hs₀ hs₁ hz hpack

end Erdos361.Row17
