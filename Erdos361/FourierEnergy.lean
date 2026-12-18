module

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace Erdos361

variable {n : ℕ} [NeZero n]

/-- The Fourier coefficient uses probability measure on the cyclic group. -/
noncomputable def fourierCoeff (f : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ZMod.dft f r

private theorem dft_sum_pair (f g : ZMod n → ℂ) :
    ∑ r, ZMod.dft f r * g r = ∑ x, f x * ZMod.dft g x := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1 with x
  congr 1 with r
  rw [mul_comm r x]
  ring

private theorem dft_conj_dft (f : ZMod n → ℂ) (x : ZMod n) :
    ZMod.dft (fun r => conj (ZMod.dft f r)) x = (n : ℂ) * conj (f x) := by
  calc
    _ = conj (ZMod.dft (ZMod.dft f) (-x)) := by
      rw [ZMod.dft_apply, ZMod.dft_apply, map_sum]
      apply sum_congr rfl
      intro r _
      simp only [smul_eq_mul, map_mul, mul_neg, neg_neg, ZMod.stdAddChar_apply,
        AddChar.map_neg_eq_inv]
      rw [Complex.inv_eq_conj (Circle.norm_coe _)]
    _ = _ := by simp [ZMod.dft_dft, smul_eq_mul]

private theorem dft_energy (f : ZMod n → ℂ) :
    ∑ r, ‖ZMod.dft f r‖ ^ 2 = (n : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj']
  rw [dft_sum_pair]
  simp only [dft_conj_dft, mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

/-- Parseval for probability-normalized Fourier coefficients. -/
theorem sum_sq_norm_fourierCoeff (f : ZMod n → ℂ) :
    ∑ r, ‖fourierCoeff f r‖ ^ 2 = (n : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  simp only [fourierCoeff, norm_mul, norm_inv, RCLike.norm_natCast, mul_pow, ← mul_sum,
    dft_energy]
  field_simp

private theorem fourier_energy_le_one (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ r, ‖fourierCoeff f r‖ ^ 2 ≤ 1 := by
  rw [sum_sq_norm_fourierCoeff]
  have hsum : ∑ x, ‖f x‖ ^ 2 ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _ : ZMod n, (1 : ℝ) := sum_le_sum fun i _ => by nlinarith [hf i, norm_nonneg (f i)]
      _ = _ := by simp [ZMod.card]
  calc
    _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := inv_mul_cancel₀ (NeZero.ne _)

/-- A bounded function has every Fourier coefficient bounded by one. -/
theorem norm_fourierCoeff_le_one (f : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (r : ZMod n) :
    ‖fourierCoeff f r‖ ≤ 1 := by
  have h := single_le_sum (s := (univ : Finset (ZMod n))) (f := fun t => ‖fourierCoeff f t‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ r)
  have hb := h.trans (fourier_energy_le_one f hf)
  nlinarith [norm_nonneg (fourierCoeff f r)]

/-- Cauchy-Schwarz for the Fourier coefficients of two bounded functions. -/
theorem sum_norm_fourierCoeff_mul_le_one (f g : ZMod n → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ r, ‖fourierCoeff f r‖ * ‖fourierCoeff g r‖ ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun r => ‖fourierCoeff f r‖)
    (fun r => ‖fourierCoeff g r‖)
  have hfg := mul_le_mul (fourier_energy_le_one f hf) (fourier_energy_le_one g hg)
    (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [h.trans hfg]

end Erdos361
