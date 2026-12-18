module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Linear-programming duality for nonnegative masses

If nonnegative multipliers on rows `∑ t, coeff p t * m t ≤ bound p` put load at least one
on every bin, then the total mass is at most the weighted sum of the bounds. This is the
soundness of every dual certificate of a cell.
-/

@[expose] public section

namespace Erdos361.Certificates

/-- Exchange the sum over a finite set of variables with the sum over rows. -/
theorem sum_load_mul_finset {ι κ K : Type*} [CommRing K] (rows : List ι) (s : Finset κ)
    (weight : ι → K) (coeff : ι → κ → K) (m : κ → K) :
    ∑ t ∈ s, (rows.map fun p => weight p * coeff p t).sum * m t =
      (rows.map fun p => weight p * ∑ t ∈ s, coeff p t * m t).sum := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      Finset.mul_sum, mul_assoc]

/-- A dual certificate bounds the total of nonnegative masses that satisfy its rows, for masses
indexed by any finite set and valued in any ordered ring. -/
theorem sum_le_of_dual_finset {ι κ K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]
    (rows : List ι) (s : Finset κ) (weight : ι → K) (coeff : ι → κ → K) (bound : ι → K)
    (m : κ → K) (hm : ∀ t ∈ s, 0 ≤ m t) (hw : ∀ p ∈ rows, 0 ≤ weight p)
    (hrow : ∀ p ∈ rows, ∑ t ∈ s, coeff p t * m t ≤ bound p)
    (hload : ∀ t ∈ s, 1 ≤ (rows.map fun p => weight p * coeff p t).sum) :
    ∑ t ∈ s, m t ≤ (rows.map fun p => weight p * bound p).sum := by
  calc ∑ t ∈ s, m t
      ≤ ∑ t ∈ s, (rows.map fun p => weight p * coeff p t).sum * m t :=
        Finset.sum_le_sum fun t ht => le_mul_of_one_le_left (hm t ht) (hload t ht)
    _ = (rows.map fun p => weight p * ∑ t ∈ s, coeff p t * m t).sum :=
        sum_load_mul_finset rows s weight coeff m
    _ ≤ (rows.map fun p => weight p * bound p).sum :=
        List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hrow p hp) (hw p hp)

/-- A finite-set dual bounds a constant multiple of the sum of nonnegative masses. -/
theorem mul_sum_le_of_dual_finset {ι α : Type*} (rows : List ι) (bins : Finset α)
    (weight : ι → ℝ) (coeff : ι → α → ℝ) (bound : ι → ℝ) (m : α → ℝ) (obj : ℝ)
    (hm : ∀ t ∈ bins, 0 ≤ m t) (hw : ∀ p ∈ rows, 0 ≤ weight p)
    (hrow : ∀ p ∈ rows, ∑ t ∈ bins, coeff p t * m t ≤ bound p)
    (hload : ∀ t ∈ bins, obj ≤ (rows.map fun p => weight p * coeff p t).sum) :
    obj * (∑ t ∈ bins, m t) ≤ (rows.map fun p => weight p * bound p).sum := by
  calc obj * (∑ t ∈ bins, m t)
      = ∑ t ∈ bins, obj * m t := Finset.mul_sum _ _ _
    _ ≤ ∑ t ∈ bins, (rows.map fun p => weight p * coeff p t).sum * m t :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hload t ht) (hm t ht)
    _ = (rows.map fun p => weight p * ∑ t ∈ bins, coeff p t * m t).sum :=
      sum_load_mul_finset rows bins weight coeff m
    _ ≤ (rows.map fun p => weight p * bound p).sum :=
      List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hrow p hp) (hw p hp)

/-- Exchange the sum over consecutive bins with the sum over rows. -/
theorem sum_load_mul {ι : Type*} (rows : List ι) (N : ℕ) (weight : ι → ℝ)
    (coeff : ι → ℕ → ℝ) (m : ℕ → ℝ) :
    ∑ t ∈ Finset.range N, (rows.map fun p => weight p * coeff p t).sum * m t =
      (rows.map fun p => weight p * ∑ t ∈ Finset.range N, coeff p t * m t).sum :=
  sum_load_mul_finset rows _ weight coeff m

/-- A dual certificate bounds the total of nonnegative masses that satisfy its rows. -/
theorem sum_le_of_dual {ι : Type*} (rows : List ι) (N : ℕ) (weight : ι → ℝ)
    (coeff : ι → ℕ → ℝ) (bound : ι → ℝ) (m : ℕ → ℝ) (hm : ∀ t, 0 ≤ m t)
    (hw : ∀ p ∈ rows, 0 ≤ weight p)
    (hrow : ∀ p ∈ rows, ∑ t ∈ Finset.range N, coeff p t * m t ≤ bound p)
    (hload : ∀ t < N, 1 ≤ (rows.map fun p => weight p * coeff p t).sum) :
    ∑ t ∈ Finset.range N, m t ≤ (rows.map fun p => weight p * bound p).sum := by
  exact sum_le_of_dual_finset rows _ weight coeff bound m (fun t _ => hm t) hw hrow
    (fun t ht => hload t (Finset.mem_range.mp ht))

end Erdos361.Certificates
