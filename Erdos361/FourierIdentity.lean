module

public import Erdos361.FourierEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fourier expansion of a zero-sum count

The statistic uses probability measure on the tuples with sum zero. The
orthogonality of cyclic characters converts the sum constraint into a single
Fourier frequency shared by all the factors.
-/

@[expose] public section

namespace Erdos361

open Finset

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]

/-- The sum of the products over tuples with sum zero, normalized by the
number of free tuples when the family is nonempty. -/
noncomputable def zeroSumCount (f : ι → ZMod n → ℂ) : ℂ := by
  classical
  exact (n : ℂ)⁻¹ ^ Fintype.card ι * n *
    ∑ x : ι → ZMod n, if ∑ i, x i = 0 then ∏ i, f i (x i) else 0

omit [Fintype ι] in
private theorem char_prod (s : Finset ι) (x : ι → ZMod n) (r : ZMod n) :
    (∏ i ∈ s, ZMod.stdAddChar (-(x i * r))) =
    ZMod.stdAddChar (-((∑ i ∈ s, x i) * r)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, add_mul, neg_add_rev,
      AddChar.map_add_eq_mul]
    exact mul_comm _ _

private theorem char_orthogonality (t : ZMod n) :
    ∑ r : ZMod n, ZMod.stdAddChar (-(t * r)) = if t = 0 then (n : ℂ) else 0 := by
  by_cases ht : t = 0
  · simp [ht, ZMod.card]
  · rw [ite_eq_right ht]
    simp only [← neg_mul]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (neg_ne_zero.mpr ht))

/-- The normalized zero-sum count equals the sum of products of the normalized
Fourier coefficients at a common frequency. -/
theorem zeroSumCount_eq_sum_fourier (f : ι → ZMod n → ℂ) :
    zeroSumCount f = ∑ r, ∏ i, fourierCoeff (f i) r := by
  classical
  have expand (r : ZMod n) : (∏ i, fourierCoeff (f i) r) =
      (n : ℂ)⁻¹ ^ Fintype.card ι * ∑ x : ι → ZMod n,
        ZMod.stdAddChar (-((∑ i, x i) * r)) * ∏ i, f i (x i) := by
    simp only [fourierCoeff, ZMod.dft_apply, smul_eq_mul, prod_mul_distrib, prod_const,
      card_univ, Fintype.prod_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [char_prod]
  simp_rw [expand]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul, char_orthogonality]
  unfold zeroSumCount
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp_all

/-- Eliminating the final coordinate leaves the mean over the independent
coordinates and evaluates the last factor at their negative sum. -/
theorem zeroSumCount_eq_free_sum {k : ℕ} (f : Fin (k + 1) → ZMod n → ℂ) :
    zeroSumCount f = (n : ℂ)⁻¹ ^ k * ∑ x : Fin k → ZMod n,
      (∏ i, f i.castSucc (x i)) * f (Fin.last k) (-(∑ i, x i)) := by
  classical
  unfold zeroSumCount
  rw [show (fun a b : Fin (k + 1) => Classical.propDecidable (a = b)) = instDecidableEqFin _
    from Subsingleton.elim _ _]
  rw [Fintype.card_fin, pow_succ, mul_assoc _ _ (n : ℂ), inv_mul_cancel₀ (NeZero.ne _), mul_one]
  congr 1
  let e := Fin.snocEquiv fun _ : Fin (k + 1) => ZMod n
  let w (x : Fin (k + 1) → ZMod n) := if ∑ i, x i = 0 then ∏ i, f i (x i) else 0
  change ∑ x, w x = _
  calc
    ∑ x, w x = ∑ y, w (e y) := (e.sum_comp w).symm
    _ = _ := ?_
  rw [Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro x _
  have hprod (a : ZMod n) : (∏ i, f i (Fin.snoc (α := fun _ : Fin (k + 1) => ZMod n) x a i)) =
      (∏ i, f i.castSucc (x i)) * f (Fin.last k) a := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [w, e, Fin.snocEquiv_apply, Fin.sum_snoc, add_eq_zero_iff_neg_eq, hprod,
    sum_ite_eq, mem_univ, ite_true]

end Erdos361
