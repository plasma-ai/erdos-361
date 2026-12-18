module

public import Erdos361.FourierIdentity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Moments of finite cyclic trigonometric polynomials

Character orthogonality reduces the mean to zero-frequency tests. On the
zero-sum tuples the surviving products are those with all frequencies equal.
-/

@[expose] public section

namespace Erdos361

open Finset

variable {n : ℕ} [NeZero n] {α : Type*} [Fintype α]

/-- A finite trigonometric polynomial on a cyclic group. Distinct terms may
have the same frequency after reduction modulo `n`. -/
noncomputable def trigPolynomial (c : α → ℂ) (ξ : α → ZMod n) (x : ZMod n) : ℂ :=
  ∑ a, c a * ZMod.stdAddChar (ξ a * x)

/-- Every term of frequency `r` contributes its coefficient. -/
theorem fourierCoeff_trigPolynomial (c : α → ℂ) (ξ : α → ZMod n) (r : ZMod n) :
    fourierCoeff (trigPolynomial c ξ) r = ∑ a, if ξ a = r then c a else 0 := by
  classical
  have monomial (a : α) :
      (n : ℂ)⁻¹ * ∑ x : ZMod n, ZMod.stdAddChar (-(x * r)) *
        (c a * ZMod.stdAddChar (ξ a * x)) = if ξ a = r then c a else 0 := by
    have hchar (x : ZMod n) : ZMod.stdAddChar (-(x * r)) * (c a * ZMod.stdAddChar (ξ a * x)) =
        c a * ZMod.stdAddChar ((ξ a - r) * x) := by
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]
      rw [show -(x * r) + ξ a * x = (ξ a - r) * x by ring]
    simp_rw [hchar]
    rw [← mul_sum]
    by_cases h : ξ a = r
    · simp [h, ZMod.card, mul_comm, NeZero.ne (n : ℂ)]
    · have hzero : (∑ x : ZMod n, ZMod.stdAddChar ((ξ a - r) * x)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (sub_ne_zero.mpr h))
      simp [h, hzero]
  simp only [fourierCoeff, ZMod.dft_apply, smul_eq_mul, trigPolynomial, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => by simpa only [mul_sum] using monomial a)

/-- The mean of the polynomial is determined by its zero-frequency terms. -/
theorem mean_trigPolynomial (c : α → ℂ) (ξ : α → ZMod n) :
    (n : ℂ)⁻¹ * ∑ x, trigPolynomial c ξ x = ∑ a, if ξ a = 0 then c a else 0 := by
  simpa only [fourierCoeff, ZMod.dft_apply_zero] using fourierCoeff_trigPolynomial c ξ 0

/-- For one term from each factor, the product survives the zero-sum average
precisely when each term's frequency agrees with the designated factor. -/
theorem zeroSumCount_trigPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → Type*)
    [∀ i, Fintype (β i)] (c : (i : ι) → β i → ℂ) (ξ : (i : ι) → β i → ZMod n) (j : ι) :
    zeroSumCount (fun i => trigPolynomial (c i) (ξ i)) =
      ∑ t : (i : ι) → β i, if ∀ i, ξ i (t i) = ξ j (t j) then ∏ i, c i (t i) else 0 := by
  classical
  rw [zeroSumCount_eq_sum_fourier]
  simp_rw [fourierCoeff_trigPolynomial, Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have hs : ∀ r : ZMod n, (∏ i, if ξ i (t i) = r then c i (t i) else 0) =
      if r = ξ j (t j) then (if ∀ i, ξ i (t i) = ξ j (t j) then ∏ i, c i (t i) else 0) else 0 := by
    intro r
    by_cases hr : r = ξ j (t j)
    · subst r
      rw [ite_eq_left rfl]
      split_ifs with hall
      · simp [hall]
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
    · rw [ite_eq_right hr]
      exact prod_eq_zero (mem_univ j) (ite_eq_right (Ne.symm hr))
  simp_rw [hs]
  simp

end Erdos361
