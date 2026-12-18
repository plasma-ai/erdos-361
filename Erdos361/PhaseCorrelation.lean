module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace Erdos361

variable {α β : Type*} [Fintype α] [Nonempty α]

/-- The normalized correlation of a real function with a complex test. -/
noncomputable def phaseCorrelation (f : α → ℝ) (v : α → ℂ) : ℂ := 𝔼 x, (f x : ℂ) * v x

omit [Nonempty α] in
theorem phaseCorrelation_sub_left (f g : α → ℝ) (v : α → ℂ) :
    phaseCorrelation (fun x => f x - g x) v = phaseCorrelation f v - phaseCorrelation g v := by
  simp only [phaseCorrelation, Complex.ofReal_sub, sub_mul, Finset.expect_sub_distrib]

omit [Nonempty α] in
theorem phaseCorrelation_sub_right (f : α → ℝ) (u v : α → ℂ) :
    phaseCorrelation f (fun x => u x - v x) = phaseCorrelation f u - phaseCorrelation f v := by
  simp only [phaseCorrelation, mul_sub, Finset.expect_sub_distrib]

/-- A unit-bounded real weight cannot magnify a uniform error in its test. -/
theorem norm_phaseCorrelation_le {f : α → ℝ} {v : α → ℂ} {t : ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hv : ∀ x, ‖v x‖ ≤ t) : ‖phaseCorrelation f v‖ ≤ t := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)).trans (by simpa using hv x)

/-- Cauchy-Schwarz bounds correlation with a unit-bounded test by the
mean-square energy of the real function. -/
theorem phaseCorrelation_sq_le {f : α → ℝ} {v : α → ℂ}
    (hv : ∀ x, ‖v x‖ ≤ 1) : ‖phaseCorrelation f v‖ ^ 2 ≤ 𝔼 x, (f x) ^ 2 := by
  have hnorm : ‖phaseCorrelation f v‖ ≤ 𝔼 x, |f x| := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left (hv x) (abs_nonneg (f x))
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun x => |f x|) (fun _ : α => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const, sq_abs] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

omit [Nonempty α] in
/-- Orthogonality against all real step functions also gives orthogonality
against complex step functions with the same labels. -/
theorem phaseCorrelation_eq_zero_of_orthogonal (π : α → β) (f : α → ℝ)
    (h : ∀ w : β → ℝ, (𝔼 x, f x * w (π x)) = 0) (w : β → ℂ) :
    phaseCorrelation f (fun x => w (π x)) = 0 := by
  apply Complex.ext
  · simpa [phaseCorrelation, Complex.mul_re] using h (fun b => (w b).re)
  · simpa [phaseCorrelation, Complex.mul_im] using h (fun b => (w b).im)

end Erdos361
