module

public import Erdos361.Certificates.LowBandsDense.Band5Aperiodic
public import Erdos361.UpperBound.Outer.LowBands.Band5PureCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rounding the Band 5 pure-word mass bound -/

@[expose] public section

namespace Erdos361

open Certificates.Band5Onset Certificates.LowBandsDense.Band5ShiftedScan

/-- The preliminary scan rounds a quotient upward when its denominator is positive. -/
theorem band5_div_le_ceilDiv {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / d ≤ (ceilDiv n d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have hmul : n ≤ ceilDiv n d * d := by
    have hmod := Nat.mod_lt (n + d - 1) hd
    have heq := Nat.mod_add_div (n + d - 1) d
    unfold ceilDiv
    rw [Nat.mul_comm ((n + d - 1) / d) d]
    omega
  exact_mod_cast hmul

/-- The preliminary scan rounds each term in the pure-word mass bound upward. -/
theorem band5_pureLevUpper_sound {span h : ℕ} {μ : ℝ} (hh : 2 ≤ h)
    (hμ : μ ≤ max (max ((span : ℝ) / massScale / 2)
      (band5PureWidth h ((span : ℝ) / massScale))) (u - 1 / h)) :
    (massScale : ℝ) * μ ≤ (pureLevUpper span h : ℝ) := by
  have hscale : 0 ≤ (massScale : ℝ) := Nat.cast_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hμ hscale
  simp only [mul_max_of_nonneg _ _ hscale] at hscaled
  have hhalf : (massScale : ℝ) * ((span : ℝ) / massScale / 2) ≤ (ceilDiv span 2 : ℝ) := by
    refine le_trans (le_of_eq ?_) (band5_div_le_ceilDiv (by decide : 0 < (2 : ℕ)))
    norm_num [massScale]
    ring
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hwidth : (massScale : ℝ) * band5PureWidth h ((span : ℝ) / massScale) ≤
      ((if h ≤ 3 then ceilDiv ((4 - h) * span + 5 * units / 8) 4
        else ceilDiv (5 * units) (8 * h) : ℕ) : ℝ) := by
    unfold band5PureWidth
    by_cases h3 : h ≤ 3
    · simp only [ite_eq_left h3]
      have hceil := band5_div_le_ceilDiv (n := (4 - h) * span + 63000) (by decide : 0 < (4 : ℕ))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show h ≤ 4 by omega)] at hceil
      refine le_trans (le_of_eq ?_) hceil
      norm_num [massScale]
      ring
    · simp only [ite_eq_right h3]
      have hceil := band5_div_le_ceilDiv (n := 5 * units) (show 0 < 8 * h by omega)
      simp only [Nat.cast_mul] at hceil
      refine le_trans (le_of_eq ?_) hceil
      norm_num [massScale, units]
      field_simp [ne_of_gt hhR]
      ring
  have hshift : (massScale : ℝ) * (u - 1 / h) ≤ ((units - 21 * units / (4 * h) : ℕ) : ℝ) := by
    have hdiv : ((21 * units / (4 * h) : ℕ) : ℝ) ≤ ((21 * units : ℕ) : ℝ) / (4 * h) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (α := ℝ) (m := 21 * units) (n := 4 * h))
    have hadd : units ≤ (units - 21 * units / (4 * h)) + 21 * units / (4 * h) := by omega
    have haddR : (units : ℝ) ≤
        ((units - 21 * units / (4 * h) : ℕ) : ℝ) + ((21 * units / (4 * h) : ℕ) : ℝ) := by
      exact_mod_cast hadd
    have heq : (massScale : ℝ) * (u - 1 / h) =
        (units : ℝ) - ((21 * units : ℕ) : ℝ) / (4 * h) := by
      norm_num [u, massScale, units]
      field_simp [ne_of_gt hhR]
      ring
    rw [heq]
    linarith
  unfold pureLevUpper
  simp only [Nat.cast_max]
  refine hscaled.trans (max_le (max_le ?_ ?_) ?_)
  · exact hhalf.trans (le_max_left _ _)
  · refine hwidth.trans ((le_max_left _ ((units - 21 * units / (4 * h) : ℕ) : ℝ)).trans ?_)
    exact le_max_right _ _
  · exact hshift.trans ((le_max_right _ _).trans (le_max_right _ _))

end Erdos361
