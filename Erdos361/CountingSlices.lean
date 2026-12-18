module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

public section

namespace Erdos361

open scoped BigOperators

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (A i)]

/-- Resampling one coordinate of every tuple counts each tuple once for every
possible entry at that coordinate. -/
private theorem sum_resample_coordinate (f : ((i : ι) → A i) → ℝ) (i : ι) :
    (∑ X, ∑ a : A i, f (Function.update X i a)) = Fintype.card (A i) * ∑ X, f X := by
  let swap : (((j : ι) → A j) × A i) ≃ (((j : ι) → A j) × A i) :=
    { toFun z := (Function.update z.1 i z.2, z.1 i)
      invFun z := (Function.update z.1 i z.2, z.1 i)
      left_inv := by rintro ⟨X, a⟩; simp
      right_inv := by rintro ⟨X, a⟩; simp }
  have h := swap.sum_comp (fun z => f z.1)
  simp only [swap, Equiv.coe_fn_mk, Fintype.sum_prod_type] at h
  rw [h]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum]

/-- An absolute bound on each two-coordinate slice bounds the full sum,
with a separate multiplicity for each of the two coordinate domains. -/
theorem abs_sum_le_of_slices (f : ((i : ι) → A i) → ℝ) (i j : ι) (η : ℝ)
    (h : ∀ X, |∑ a : A i, ∑ b : A j, f (Function.update (Function.update X i a) j b)| ≤ η) :
    (Fintype.card (A i) : ℝ) * Fintype.card (A j) * |∑ X, f X| ≤
      Fintype.card ((s : ι) → A s) * η := by
  have heq : (∑ X, ∑ a : A i, ∑ b : A j, f (Function.update (Function.update X i a) j b)) =
      (Fintype.card (A i) : ℝ) * Fintype.card (A j) * ∑ X, f X := by
    rw [sum_resample_coordinate (fun X => ∑ b : A j, f (Function.update X j b)) i,
      sum_resample_coordinate f j, mul_assoc]
  have hbound : |∑ X, ∑ a : A i, ∑ b : A j, f (Function.update (Function.update X i a) j b)| ≤
      Fintype.card ((s : ι) → A s) * η := by
    calc
      _ ≤ ∑ X, |∑ a : A i, ∑ b : A j, f (Function.update (Function.update X i a) j b)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _X : (s : ι) → A s, η := Finset.sum_le_sum (fun X _ => h X)
      _ = _ := by simp
  rwa [heq, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hbound

end Erdos361
