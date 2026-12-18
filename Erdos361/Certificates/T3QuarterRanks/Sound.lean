module

public import Erdos361.Certificates.Ranks.Sound
public import Erdos361.Certificates.T3QuarterRanks.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the quarter rank checker -/

@[expose] public section

namespace Erdos361.Certificates.T3QuarterRanks

open Ranks

/-- A checked witness bounds the rank objective by `e s/4` at every cutoff of the strip
`[2/5, 5/12]` with budget at least `1 - s`. The comparison is affine in `s`, so it interpolates
between the endpoints. -/
theorem quarterOK_sound {e m : ℕ} {s L : ℝ} {z : ℕ → ℝ} {w : Witness}
    (he : 0 < e) (hlo : 2 / 5 ≤ s) (hhi : s ≤ 5 / 12) (hL : 1 - s ≤ L)
    (hz : RankCosts 210 e m L z) (hw : quarterOK e m w = true) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * s / 4 := by
  cases h : credit 210 e m w with
  | none => simp [quarterOK, h] at hw
  | some weight =>
    simp only [quarterOK, h, Bool.and_eq_true_iff] at hw
    have hleft := capOK_sound hw.1
    have hright := capOK_sound hw.2
    norm_num [NQ.val_ofFrac, NQ.val_ofNat] at hleft hright
    have hcharge := credit_sound he hz h
    have hnonneg : (0 : ℝ) ≤ weight.val := by exact_mod_cast weight.val_nonneg
    have hbudget := mul_le_mul_of_nonneg_right hL hnonneg
    nlinarith only [mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hhi),
      mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hlo), hbudget, hcharge]

end Erdos361.Certificates.T3QuarterRanks
