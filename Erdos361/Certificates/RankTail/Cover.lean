module

public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.RankTail.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Affine interpolation of the four large-order rank knots -/

@[expose] public section

namespace Erdos361.Certificates.RankTail

open Affine

/-- The paired and unpaired contributions in the large-order rank envelope. -/
noncomputable def envelope (c t : ℝ) : ℝ :=
  c / 251 + c * t - (29 / 200) * max 0 (t - 1 / 5) - (29 / 600) * max 0 (t - 1 / 4) +
    (3 / 5 - 2 * t) * (c - 29 / 100)

/-- The four endpoint comparisons extend across the three intervals of unpaired ranks. -/
theorem envelope_le {c t : ℝ} (hl : 9 / 22 ≤ c) (hh : c ≤ 17 / 36)
        : envelope c t ≤ (2 * c - 1 / 4) / 5 := by
  have data := checkList_sound knots_ok (c := c)
    (by norm_num [NQ.val, NQ.den]; exact hl) (by norm_num [NQ.val, NQ.den]; exact hh)
  norm_num [knots, Gate.Holds, NQ.val, NQ.den] at data
  obtain ⟨_, h₁, h₂, _⟩ := data
  unfold envelope
  by_cases h5 : t ≤ 1 / 5
  · rw [max_eq_left (by linarith : t - 1 / 5 ≤ 0), max_eq_left (by linarith : t - 1 / 4 ≤ 0)]
    nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ 29 / 50 - c by linarith)]
  by_cases h4 : t ≤ 1 / 4
  · rw [max_eq_right (by linarith : 0 ≤ t - 1 / 5), max_eq_left (by linarith : t - 1 / 4 ≤ 0)]
    rcases le_total c (87 / 200) with hc | hc
    · nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hc)]
    · nlinarith only [h₁, mul_nonneg (show 0 ≤ t - 1 / 5 by linarith) (sub_nonneg.mpr hc)]
  · rw [max_eq_right (by linarith : 0 ≤ t - 1 / 5), max_eq_right (by linarith : 0 ≤ t - 1 / 4)]
    nlinarith only [h₂, mul_nonneg (show 0 ≤ t - 1 / 4 by linarith)
      (show 0 ≤ c - 29 / 75 by linarith)]

end Erdos361.Certificates.RankTail
