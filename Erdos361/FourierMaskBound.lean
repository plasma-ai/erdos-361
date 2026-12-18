module

public import Erdos361.FourierCounts
import Mathlib.Tactic.Linarith

/-!
# Counting a mask dominated by a Fourier approximation

The real zero-sum statistic is monotone for nonnegative weights. Domination by
a multiple of the conditional average and the Fourier replacement bound control
the count of a mask in terms of the original functions.
-/

@[expose] public section

namespace Erdos361

open Finset

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]

/-- The normalized zero-sum correlation for real weights. -/
noncomputable def zeroSumCountReal (f : ι → ZMod n → ℝ) : ℝ := by
  classical
  exact (n : ℝ)⁻¹ ^ Fintype.card ι * n *
    ∑ x : ι → ZMod n, if ∑ i, x i = 0 then ∏ i, f i (x i) else 0

theorem ofReal_zeroSumCountReal (f : ι → ZMod n → ℝ) :
    (zeroSumCountReal f : ℂ) = zeroSumCount (fun i x => (f i x : ℂ)) := by
  classical
  simp [zeroSumCountReal, zeroSumCount, apply_ite Complex.ofReal]

/-- Monotonicity of the statistic on nonnegative functions. -/
theorem zeroSumCountReal_mono (f g : ι → ZMod n → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hfg : ∀ i x, f i x ≤ g i x) :
    zeroSumCountReal f ≤ zeroSumCountReal g := by
  classical
  unfold zeroSumCountReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · exact Finset.prod_le_prod₀ (fun i _ => hf i _) (fun i _ => hfg i _)
  · exact le_rfl

/-- Multiplying every factor by the same scalar multiplies the statistic by
that scalar to the power of the number of factors. -/
theorem zeroSumCountReal_scale (f : ι → ZMod n → ℝ) (θ : ℝ) :
    zeroSumCountReal (fun i x => θ * f i x) = θ ^ Fintype.card ι * zeroSumCountReal f := by
  classical
  unfold zeroSumCountReal
  simp only [prod_mul_distrib, prod_const, card_univ]
  rw [mul_left_comm (θ ^ Fintype.card ι)]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp

/-- For indicator functions the statistic is the number of solutions divided
by the number of unrestricted zero-sum tuples. -/
theorem zeroSumCount_indicator {k : ℕ} (hk : 0 < k) (A : Fin k → Finset (ZMod n)) :
    zeroSumCountReal (fun i x => if x ∈ A i then 1 else 0) =
      ((univ.filter (fun x : Fin k → ZMod n => (∑ i, x i) = 0 ∧ ∀ i, x i ∈ A i)).card : ℝ) /
        (n : ℝ) ^ (k - 1) := by
  classical
  unfold zeroSumCountReal
  have hprod (x : Fin k → ZMod n) : (∏ i, if x i ∈ A i then (1 : ℝ) else 0) =
      if ∀ i, x i ∈ A i then 1 else 0 := by
    by_cases h : ∀ i, x i ∈ A i
    · simp [h]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [hprod, ← ite_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_fin]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Nat.succ_sub_one, pow_succ, mul_assoc, inv_mul_cancel₀ hn, mul_one, div_eq_mul_inv,
    inv_pow]
  rw [mul_comm]
  apply congrArg (fun z : ℕ => (z : ℝ) * ((n : ℝ) ^ l)⁻¹)
  apply congrArg Finset.card
  ext x
  simp

/-- If a mask is dominated by a rescaled average, then its count is controlled
by the original count and the Fourier errors of the averages. -/
theorem zeroSumCount_mask_bound (hcard : 3 ≤ Fintype.card ι)
    (f g b : ι → ZMod n → ℝ)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1)
    (hb : ∀ i x, 0 ≤ b i x) {θ η : ℝ} (hθ : 0 < θ)
    (hdom : ∀ i x, θ * b i x ≤ g i x)
    (herr : ∀ i r, ‖fourierCoeff (fun x => ((f i x - g i x : ℝ) : ℂ)) r‖ ≤ η) :
    zeroSumCountReal b ≤ (zeroSumCountReal f + Fintype.card ι * η) / θ ^ Fintype.card ι := by
  classical
  have hchange := norm_zeroSumCount_sub_le_sum_fourier_errors hcard
    (fun i x => (f i x : ℂ)) (fun i x => (g i x : ℂ))
    (fun i x => by simpa [abs_of_nonneg (hf i x).1] using (hf i x).2)
    (fun i x => by simpa [abs_of_nonneg (hg i x).1] using (hg i x).2)
    (fun _ => η) (fun i r => by simpa only [Complex.ofReal_sub, Pi.sub_def] using herr i r)
  rw [← ofReal_zeroSumCountReal, ← ofReal_zeroSumCountReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hchange
  have hupper := (abs_le.mp hchange).1
  simp only [sum_const, card_univ, nsmul_eq_mul] at hupper
  apply (le_div_iff₀ (pow_pos hθ _)).mpr
  rw [mul_comm, ← zeroSumCountReal_scale]
  exact (zeroSumCountReal_mono _ _ (fun i x => mul_nonneg hθ.le (hb i x)) hdom).trans
    (by linarith)

end Erdos361
