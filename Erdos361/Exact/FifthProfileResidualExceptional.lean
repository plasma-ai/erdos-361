module

public import Erdos361.UpperBound.Outer.LowBands.Band5TerminalCover
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two terminal words on the exceptional fifth-band cell -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

private theorem fifth_order_ge_eight {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 420) : 8 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- A second word rules out equality for the two-row cell. Both
words use the same upper bounds for the spacing and the strip width. -/
theorem fifth_residual_exceptional {a : ℝ} {D : ℕ} {mass P L : ℕ → ℝ}
    (ha : 0 < a) (hlo : 19 / 252 < a) (hhi : a ≤ 5 / 63)
    (ht : ScalarTerminalMixedRows 5 420 28 D a mass) (_hnonneg : ∀ j, 0 ≤ mass j)
    (hm : ScalarRowModel 5 a P L (real (band5TopCap false))
      (real (band5StripCap false)) mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ 238095 / 10000000 := by
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hf : ⌊bandJoin 5 / a⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by rw [hjoin]; positivity), le_div_iff₀ ha, div_lt_iff₀ ha]
    norm_num [hjoin]
    constructor <;> linarith
  have hi : 0 < ⌊bandJoin 5 / a⌋₊ - 1 := by rw [hf]; decide
  have hwidth : bandJoin 5 - ⌊bandJoin 5 / a⌋₊ * a ≤ 5 / 126 := by
    rw [hf, hjoin]
    push_cast
    linarith
  have h₀ : mass 0 ≤ 1 / 63 := by
    have hcap : real (band5TopCap false) = 1 / 5 := by
      norm_num [band5TopCap, real, NQ.val_ofFrac]
    have h := (hm.1 0 hi).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
    rw [hcap] at h
    linarith
  have h₂ := ht.word_le_frozen (r := 2) (u := 6) (large := 17 / 14) (small := 14 / 9)
    ha hhi (by norm_num) hwidth hi (by decide) (by decide)
    (by rw [hf, hjoin]; norm_num; linarith) (by
      intro d j k hd _ hm hj hk hrank
      have hmin := fifth_order_ge_eight hd hm
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      constructor
      · intro h
        rw [div_le_div_iff₀ hd' (by norm_num)]
        exact_mod_cast (show (2 * j + 6 * k) * 9 ≤ 14 * d by split at hrank <;> omega)
      · intro h
        rw [div_le_div_iff₀ hd' (by norm_num)]
        exact_mod_cast (show (2 * j + 6 * k) * 14 ≤ 17 * d by split at hrank <;> omega))
  have h₅ := ht.word_le_frozen (r := 5) (u := 1) (large := 8 / 7) (small := 3 / 2)
    ha hhi (by norm_num) hwidth hi (by decide) (by decide)
    (by rw [hf, hjoin]; norm_num; linarith) (by
      intro d j k hd _ hm hj hk hrank
      have hmin := fifth_order_ge_eight hd hm
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hr : 5 * j + 1 * k ≤ d + 4 := by split at hrank <;> omega
      constructor
      · intro h
        rw [div_le_div_iff₀ hd' (by norm_num)]
        exact_mod_cast (show (5 * j + 1 * k) * 2 ≤ 3 * d by omega)
      · intro h
        rw [div_le_div_iff₀ hd' (by norm_num)]
        exact_mod_cast (show (5 * j + 1 * k) * 7 ≤ 8 * d by omega))
  norm_num [hf, Finset.sum_range_succ] at h₂ h₅ ⊢
  rcases h₂ with h | h | h <;> rcases h₅ with g | g | g <;>
    linarith only [h, g, h₀]

end Erdos361.Reciprocal
