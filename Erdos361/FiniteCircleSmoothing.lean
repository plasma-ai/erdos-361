module

public import Erdos361.MaskStatisticsExpansion
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
# Finite Fejér smoothing on the circle

Sampling shifted Fejér kernels on the grid of size equal to the kernel
parameter makes their sum exactly one. This gives a positive averaging
operator with prescribed Fourier support and no integration.
-/

public section

namespace Erdos361

open Finset

private theorem fourier_translate (k : ℤ) (x y : UnitAddCircle) :
    fourier k (x - y) = fourier k x * fourier (-k) y := by
  rw [fourier_apply, smul_sub, sub_eq_add_neg, AddCircle.toCircle_add,
    ← neg_smul, Circle.coe_mul]
  rfl

/-- A translate of the squared geometric sum, scaled to have total mass one
over all grid translates. -/
noncomputable def fejerWeight (m : ℕ) [NeZero m] (x : UnitAddCircle) (j : ZMod m) : ℝ :=
  ‖∑ i : Fin m, fourier (i.val : ℤ) (x - ZMod.toAddCircle j)‖ ^ 2 / (m : ℝ) ^ 2

theorem fejerWeight_nonneg (m : ℕ) [NeZero m] (x : UnitAddCircle) (j : ZMod m) :
    0 ≤ fejerWeight m x j := by
  unfold fejerWeight
  positivity

private theorem fejerWeight_cast (m : ℕ) [NeZero m] (x : UnitAddCircle) (j : ZMod m) :
    (fejerWeight m x j : ℂ) = (m : ℂ)⁻¹ * (m : ℂ)⁻¹ *
      ∑ a : Fin m × Fin m, fourier ((a.1.val : ℤ) - a.2.val) x *
        fourier (-((a.1.val : ℤ) - a.2.val)) (ZMod.toAddCircle j) := by
  unfold fejerWeight
  push_cast
  rw [← Complex.mul_conj', map_sum, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← fourier_neg, ← fourier_add, ← sub_eq_add_neg,
    fourier_translate]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private theorem fin_diff_cast_eq_zero (m : ℕ) (a b : Fin m) :
    (((a.val : ℤ) - b.val : ℤ) : ZMod m) = 0 ↔ a = b := by
  rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
    Fin.ext_iff]

theorem sum_fejerWeight (m : ℕ) [NeZero m] (x : UnitAddCircle) :
    ∑ j : ZMod m, fejerWeight m x j = 1 := by
  classical
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  apply Complex.ofReal_injective
  push_cast
  simp_rw [fejerWeight_cast, fourier_int_grid]
  rw [← Finset.mul_sum, mul_assoc]
  change (m : ℂ)⁻¹ * ((m : ℂ)⁻¹ * ∑ j, trigPolynomial
    (fun a : Fin m × Fin m => fourier ((a.1.val : ℤ) - a.2.val) x)
    (fun a => ((-((a.1.val : ℤ) - a.2.val) : ℤ) : ZMod m)) j) = 1
  rw [mean_trigPolynomial, Fintype.sum_prod_type]
  simp only [Int.cast_neg, neg_eq_zero, fin_diff_cast_eq_zero]
  have hdiag (a : Fin m) :
      (∑ b : Fin m, if a = b then fourier ((a.val : ℤ) - b.val) x else 0) = 1 := by
    rw [sum_eq_single a]
    · simp only [ite_true, sub_self, fourier_zero]
    · intro b _ hb
      exact ite_eq_right (Ne.symm hb)
    · simp
  simp_rw [hdiag]
  simp [hm, nsmul_eq_mul]

/-- A circle point has a real representative of absolute value at most one half,
whose absolute value is the circle norm. -/
theorem exists_circle_lift_norm (x : UnitAddCircle) :
    ∃ u : ℝ, (u : UnitAddCircle) = x ∧ |u| = ‖x‖ ∧ |u| ≤ 1 / 2 := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨v - (round v : ℝ), ?_, (UnitAddCircle.norm_eq (x := v)).symm, abs_sub_round v⟩
  rw [QuotientAddGroup.mk_sub]
  have hint : (((round v : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff 1).mpr
    exact ⟨round v, by simp [zsmul_eq_mul]⟩
  rw [hint, sub_zero]

private theorem fourier_chord_lower (x : UnitAddCircle) :
    4 * ‖x‖ ≤ ‖fourier 1 x - 1‖ := by
  obtain ⟨u, rfl, hu, hhalf⟩ := exists_circle_lift_norm x
  rw [← hu, fourier_coe_apply]
  norm_num only [Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) =
      Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have h := Real.mul_abs_le_abs_sin (x := Real.pi * u) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos])
    rwa [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
      div_mul_cancel₀ _ Real.pi_ne_zero] at h
  rw [show 2 * Real.pi * u / 2 = Real.pi * u by ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith

private theorem fourier_nat (i : ℕ) (x : UnitAddCircle) :
    fourier (i : ℤ) x = fourier 1 x ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem fejerWeight_le_of_dist (m : ℕ) [NeZero m] (x : UnitAddCircle) (j : ZMod m)
    {τ : ℝ} (hτ : 0 < τ) (hfar : τ ≤ dist x (ZMod.toAddCircle j)) :
    fejerWeight m x j ≤ τ⁻¹ ^ 2 / (m : ℝ) ^ 2 := by
  let t := x - ZMod.toAddCircle j
  let a := fourier 1 t
  have hd : 4 * τ ≤ ‖a - 1‖ := by
    have h := fourier_chord_lower t
    rw [dist_eq_norm] at hfar
    dsimp [a, t] at h ⊢
    linarith
  have ha : a ≠ 1 := by
    intro ha
    rw [ha, sub_self, norm_zero] at hd
    linarith
  have hanorm : ‖a‖ = 1 := by rw [show a = fourier 1 t from rfl, fourier_apply, Circle.norm_coe]
  have hsum : ‖∑ i : Fin m, fourier (i.val : ℤ) t‖ ≤ τ⁻¹ := by
    simp_rw [fourier_nat]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq ha, norm_div]
    have hpos : 0 < ‖a - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    apply (div_le_iff₀ hpos).mpr
    have hnorm := norm_sub_le (a ^ m) 1
    rw [norm_pow, hanorm, one_pow, norm_one] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hτ.le)
    rw [← mul_assoc, mul_comm τ⁻¹ 4, mul_assoc, inv_mul_cancel₀ hτ.ne', mul_one] at hmul
    linarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (by positivity)

/-- Averaging arbitrary grid values by Fejér weights gives a trigonometric
polynomial whose frequencies have absolute value at most `m`. -/
theorem exists_fejer_expansion (m : ℕ) [NeZero m] (f : ZMod m → ℝ) :
    ∃ c : ℤ →₀ ℂ, (∀ k ∈ c.support, k.natAbs ≤ m) ∧ ∀ x : UnitAddCircle,
      ((∑ j : ZMod m, fejerWeight m x j * f j : ℝ) : ℂ) =
        ∑ k ∈ c.support, c k * fourier k x := by
  classical
  let k (a : Fin m × Fin m) : ℤ := (a.1.val : ℤ) - a.2.val
  let A (j : ZMod m) (a : Fin m × Fin m) : ℂ :=
    (m : ℂ)⁻¹ * (m : ℂ)⁻¹ * fourier (-k a) (ZMod.toAddCircle j) * f j
  let c : ℤ →₀ ℂ := ∑ j : ZMod m, ∑ a : Fin m × Fin m, Finsupp.single (k a) (A j a)
  refine ⟨c, ?_, ?_⟩
  · intro t ht
    by_contra! hlarge
    apply (Finsupp.mem_support_iff.mp ht)
    dsimp [c]
    simp only [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
    apply Finsupp.single_eq_of_ne
    intro he
    have h1 := a.1.isLt
    have h2 := a.2.isLt
    dsimp [k] at he
    omega
  · intro x
    change _ = c.sum fun t v => v * fourier t x
    have hzero (t : ℤ) : (0 : ℂ) * fourier t x = 0 := zero_mul _
    have hadd (t : ℤ) (v w : ℂ) : (v + w) * fourier t x =
        v * fourier t x + w * fourier t x := add_mul ..
    simp_rw [c, Finsupp.sum_finsetSum _ _ (fun t v => v * fourier t x) hzero hadd,
      Finsupp.sum_single_index (h := fun t v => v * fourier t x) (hzero _)]
    push_cast
    simp_rw [fejerWeight_cast, mul_sum, sum_mul]
    exact sum_congr rfl (fun j _ => sum_congr rfl (fun a _ => by dsimp [A, k]; ring))

end Erdos361
