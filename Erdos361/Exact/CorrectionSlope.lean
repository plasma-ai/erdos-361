module

public import Erdos361.UpperBound.FullStatementBridge
public import Mathlib.Analysis.Real.Sqrt
import Erdos361.FinalAssembly
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Identifying the leading coefficient of a count with a square-root correction -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A fixed candidate that gives the maximum up to bounded error
must eventually have the leading coefficient of the target. -/
theorem correction_slope {c : ℝ} (hc : 0 < c) (a b C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      |(maximumSizeReal c n : ℝ) - (a * n + Real.sqrt (2 * (b * n)))| ≤ C →
        leadingCoefficient c n = a := by
  have hall : ∀ᶠ n : ℕ in atTop, ∀ l ∈ Set.range (leadingCoefficient c),
      leadingCoefficient c n = l →
      |(maximumSizeReal c n : ℝ) - (a * n + Real.sqrt (2 * (b * n)))| ≤ C → l = a := by
    apply (eventually_all_finite (leadingCoefficient_finite_range hc)).mpr
    intro l _
    by_cases he : l = a
    · exact Eventually.of_forall fun _ _ _ => he
    let δ := |l - a| / 4
    have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
    obtain ⟨N, hN, hbound⟩ := leading_term_proved c δ hc hδ
    filter_upwards [eventually_ge_atTop N, tendsto_natCast_atTop_atTop.eventually_gt_atTop (C / δ),
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * b / δ ^ 2)] with n hn hC hb hl h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hn
    have hsmall := (div_lt_iff₀ hδ).mp hC
    have hsqrt : Real.sqrt (2 * (b * n)) ≤ δ * n := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      have hlin := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hb
      linarith only [mul_lt_mul_of_pos_right hlin hnR]
    have hlead := hbound n hn
    rw [hl] at hlead
    obtain ⟨hlo, hhi⟩ := abs_le.mp hlead
    have hleft := (le_div_iff₀ hnR).mp (le_sub_iff_add_le.mp hlo)
    have hright := (div_le_iff₀ hnR).mp (sub_le_iff_le_add.mp hhi)
    obtain ⟨hlow, hhigh⟩ := abs_le.mp h
    have hgap : |(l - a) * n| < 4 * δ * n := by
      apply abs_lt.mpr
      constructor
      · linarith only [hright, hlow, hsmall, Real.sqrt_nonneg (2 * (b * n)), mul_pos hδ hnR]
      · linarith only [hleft, hhigh, hsmall, hsqrt, mul_pos hδ hnR]
    rw [abs_mul, abs_of_pos hnR] at hgap
    unfold δ at hgap
    linarith only [hgap]
  filter_upwards [hall] with n hn
  exact hn _ ⟨n, rfl⟩ rfl

end Erdos361.Reciprocal
