module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Approximation of a union of phase rectangles

A rectangle carries the product of its coordinate arc weights. If the
weights in each coordinate have total mass at most one, the sum over any
mask has the same bound. Perturbing the weights costs at most the sum of
their coordinate errors over the rectangles retained by the mask.
-/

@[expose] public section

namespace Erdos361

open Finset

variable {ι : Type*} [Fintype ι] {β : ι → Type*}

/-- Weight of a union of cells of a product partition. The index of a cell
specifies one arc in each coordinate. -/
noncomputable def maskWeight (mask : Finset ((i : ι) → β i)) (w : (i : ι) → β i → ℝ) : ℝ :=
  ∑ cell ∈ mask, ∏ i, w i (cell i)

/-- For exact disjoint arc indicators the mask weight is its indicator.
Boundary points need not lie in any open arc. -/
theorem maskWeight_indicator (mask : Finset ((i : ι) → β i))
    (arc : (i : ι) → β i → Prop) [∀ i, DecidablePred (arc i)]
    (hdisj : ∀ i j k, arc i j → arc i k → j = k) :
    maskWeight mask (fun i j => if arc i j then 1 else 0) =
      if ∃ cell ∈ mask, ∀ i, arc i (cell i) then 1 else 0 := by
  classical
  unfold maskWeight
  simp_rw [Fintype.prod_boole]
  split_ifs with h
  · obtain ⟨c, hc, hhit⟩ := h
    rw [sum_eq_single c]
    · simp [hhit]
    · intro b _ hbc
      refine ite_eq_right fun hb => hbc (funext fun i => hdisj i _ _ (hb i) (hhit i))
    · simp [hc]
  · apply sum_eq_zero
    intro b hb
    exact ite_eq_right fun hhit => h ⟨b, hb, hhit⟩

/-- Coordinatewise subprobability weights give a subprobability on the
selected rectangles. -/
theorem maskWeight_mem_unitInterval [∀ i, Fintype (β i)] (mask : Finset ((i : ι) → β i))
    (w : (i : ι) → β i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (htotal : ∀ i, ∑ j, w i j ≤ 1) :
    maskWeight mask w ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hprod (cell : (i : ι) → β i) : 0 ≤ ∏ i, w i (cell i) :=
    prod_nonneg fun i _ => hw i _
  constructor
  · exact sum_nonneg fun c _ => hprod c
  · calc
      maskWeight mask w ≤ ∑ c : (i : ι) → β i, ∏ i, w i (c i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hprod c
      _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum w).symm
      _ ≤ 1 := prod_le_one₀ (fun i _ => sum_nonneg fun j _ => hw i j) (fun i _ => htotal i)

omit [Fintype ι] in
private theorem abs_prod_sub_prod_le (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    calc
      _ = |(a j - b j) * (∏ i ∈ s, a i) + b j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)| := by
        congr 1
        ring
      _ ≤ |(a j - b j) * (∏ i ∈ s, a i)| + |b j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i)| :=
        abs_add_le _ _
      _ ≤ |a j - b j| + |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hb j).1,
          abs_of_nonneg (prod_nonneg fun i _ => (ha i).1)]
        exact add_le_add
          (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun i _ => (ha i).1)
            (fun i _ => (ha i).2))) (mul_le_of_le_one_left (abs_nonneg _) (hb j).2)
      _ ≤ _ := add_le_add_right ih _

/-- A union of cells has pointwise error at most the sum of the errors of
the coordinate weights over its cells. -/
theorem abs_maskWeight_sub_le (mask : Finset ((i : ι) → β i))
    (a b : (i : ι) → β i → ℝ) (ha : ∀ i j, a i j ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i j, b i j ∈ Set.Icc (0 : ℝ) 1) :
    |maskWeight mask a - maskWeight mask b| ≤
      ∑ cell ∈ mask, ∑ i, |a i (cell i) - b i (cell i)| := by
  unfold maskWeight
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  exact abs_prod_sub_prod_le univ _ _ (fun i => ha i _) (fun i => hb i _)

/-- Coordinate error bounds in normalized counting measure lift to a mask
on the same finite sample space. -/
theorem maskWeight_mean_error {X : Type*} [Fintype X] (mask : Finset ((i : ι) → β i))
    (a b : X → (i : ι) → β i → ℝ) (err : (i : ι) → β i → ℝ)
    (ha : ∀ x i j, a x i j ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ x i j, b x i j ∈ Set.Icc (0 : ℝ) 1)
    (herr : ∀ i j, (Fintype.card X : ℝ)⁻¹ * ∑ x, |a x i j - b x i j| ≤ err i j) :
    (Fintype.card X : ℝ)⁻¹ * ∑ x, |maskWeight mask (a x) - maskWeight mask (b x)| ≤
      ∑ cell ∈ mask, ∑ i, err i (cell i) := by
  calc
    _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x, ∑ cell ∈ mask, ∑ i, |a x i (cell i) - b x i (cell i)| :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => abs_maskWeight_sub_le mask _ _ (ha x) (hb x))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ cell ∈ mask, ∑ i, (Fintype.card X : ℝ)⁻¹ * ∑ x, |a x i (cell i) - b x i (cell i)| := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro cell _
      rw [sum_comm, mul_sum]
    _ ≤ _ := sum_le_sum fun cell _ => sum_le_sum fun i _ => herr i _

end Erdos361
