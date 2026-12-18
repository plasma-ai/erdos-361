module

public import Erdos361.Certificates.Ranks.Sound
public import Erdos361.Certificates.T3PairRanks.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the pair-cap rank checker -/

@[expose] public section

namespace Erdos361.Certificates.T3PairRanks

open Ranks

/-- A checked witness bounds the rank objective at every cutoff of the strip `[2/5, 11/24]`. -/
theorem pairCapOK_sound {e m : ℕ} {s L : ℝ} {z : ℕ → ℝ} {w : Witness}
    (he : 0 < e) (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (hL : 11 / 20 ≤ L)
    (hz : RankCosts 30 e m L z) (hw : pairCapOK e m w = true) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (3 * s - 1 / 2) / 7 := by
  cases h : credit 30 e m w with
  | none => simp [pairCapOK, h] at hw
  | some weight =>
    simp only [pairCapOK, h, Bool.and_eq_true_iff] at hw
    have hleft := capOK_sound hw.1
    have hright := capOK_sound hw.2
    norm_num [NQ.val_ofFrac, NQ.val_ofNat] at hleft hright
    have hcharge := credit_sound he hz h
    have hnonneg : (0 : ℝ) ≤ weight.val := by exact_mod_cast weight.val_nonneg
    have hbudget := mul_le_mul_of_nonneg_right hL hnonneg
    rcases le_total 0 ((m + 1 : ℝ) - 3 * e / 7) with hslope | hslope
    · have hstep := mul_le_mul_of_nonneg_left hhi hslope
      nlinarith only [hright, hstep, hbudget, hcharge]
    · have hstep := mul_le_mul_of_nonpos_left hlo hslope
      nlinarith only [hleft, hstep, hbudget, hcharge]

end Erdos361.Certificates.T3PairRanks
