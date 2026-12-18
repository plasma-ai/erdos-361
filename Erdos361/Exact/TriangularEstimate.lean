module

public import Erdos361.Exact.HalfExact
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The square-root approximation to the triangular correction -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A bounded error in the triangular cutoff gives a bounded error
in the square-root term. -/
theorem triangularInverse_approx {z : ℕ} {x C : ℝ} (hx : 0 ≤ x) (h : |(z : ℝ) - x| ≤ C) :
    |(triangularInverse z : ℝ) - Real.sqrt (2 * x)| ≤ 2 + Real.sqrt (2 * C) := by
  let L := triangularInverse z
  obtain ⟨hlo, hhi⟩ := triangularInverse_spec z
  change L * (L + 1) / 2 ≤ z at hlo
  change z < (L + 1) * (L + 2) / 2 at hhi
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self L
  have hlow : (L : ℝ) * (L + 1) ≤ 2 * z := by
    exact_mod_cast (show L * (L + 1) ≤ 2 * z by omega)
  have hhigh : 2 * (z : ℝ) < (L + 1) * (L + 2) := by
    exact_mod_cast (show 2 * z < (L + 1) * (L + 2) by omega)
  have hC := (abs_nonneg _).trans h
  have hs := Real.sq_sqrt (show 0 ≤ 2 * C by positivity)
  obtain ⟨hleft, hright⟩ := abs_le.mp h
  have h₁ : Real.sqrt (2 * x) ≤ L + 2 + Real.sqrt (2 * C) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    linarith only [hhigh, hleft, hs, Nat.cast_nonneg (α := ℝ) L,
      mul_nonneg (show 0 ≤ (L : ℝ) + 2 by positivity) (Real.sqrt_nonneg (2 * C))]
  have h₂ : (L : ℝ) ≤ Real.sqrt (2 * x) + Real.sqrt (2 * C) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hlow, hright, hs, Nat.cast_nonneg (α := ℝ) L,
      Real.sq_sqrt (show 0 ≤ 2 * x by positivity),
      mul_nonneg (Real.sqrt_nonneg (2 * x)) (Real.sqrt_nonneg (2 * C))]
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

end Erdos361.Reciprocal
