module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A linear lower bound for sums in an arithmetic progression -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Below the site a + dk the possible deficits are d, 2d, ..., kd.
Each can occur only once. -/
theorem fifth_low_progression {B : Finset ℕ} {a d : ℕ}
    (h : ∀ x ∈ B, ∃ i : ℕ, x = a + d * i) (k : ℕ) :
    B.card * (a + d * k) ≤ (∑ x ∈ B, x) + d * (k * (k + 1) / 2) := by
  let t := a + d * k
  let D := B.filter (· < t)
  have hle := Finset.sum_le_sum (s := B) (f := fun _ => t)
    (g := fun x => x + (t - x)) fun _ _ => by omega
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at hle
  apply hle.trans
  apply Nat.add_le_add_left
  have heq : (∑ x ∈ D, (t - x)) = ∑ x ∈ B, (t - x) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun hlt => hnot (Finset.mem_filter.mpr ⟨hx, hlt⟩))
  rw [← heq]
  let f (i : ℕ) := a + d * i
  have hsub : D ⊆ (Finset.range (k + 1)).image f := by
    intro x hx
    obtain ⟨hxB, hxt⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, rfl⟩ := h x hxB
    have hik : i < k := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hxt)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  apply (Finset.sum_le_sum_of_subset (f := fun x => t - x) hsub).trans
  by_cases hd : d = 0
  · simp [f, t, hd]
  have hinj : Function.Injective f := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel he)
  rw [Finset.sum_image hinj.injOn]
  simp only [f, t, Nat.add_sub_add_left, ← Nat.mul_sub, ← Finset.mul_sum]
  have href := Finset.sum_range_reflect (fun i => i) (k + 1)
  rw [Nat.add_sub_cancel, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (k + 1)] at href
  exact le_of_eq (congrArg (d * ·) href)

end Erdos361.Reciprocal
