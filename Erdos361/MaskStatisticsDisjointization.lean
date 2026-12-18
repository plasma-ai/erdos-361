module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith

/-!
# Disjointizing approximations to finitely many arcs

Processing the arcs in order assigns each arc a fraction of the remaining mass.
Finite products preserve the trigonometric expansion and the sum of the input
errors bounds the error of each resulting weight.
-/

@[expose] public section

namespace Erdos361
open Finset

variable {ι X : Type*} [Fintype ι] [LinearOrder ι]

/-- Give label `i` its weight times the mass left over by all earlier labels. -/
noncomputable def disjointWeight (p : ι → ℝ) (i : ι) : ℝ :=
  p i * ∏ j ∈ univ.filter (· < i), (1 - p j)

omit [Fintype ι] [LinearOrder ι] in
private theorem prod_complements_mem_unitInterval (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (s : Finset ι) :
    (∏ j ∈ s, (1 - p j)) ∈ Set.Icc 0 1 := by
  have hnonneg (j : ι) : 0 ≤ 1 - p j := sub_nonneg.mpr (hp j).2
  exact ⟨prod_nonneg (fun j _ => hnonneg j), prod_le_one₀ (fun j _ => hnonneg j)
    (fun j _ => sub_le_self _ (hp j).1)⟩

theorem disjointWeight_mem_unitInterval (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (i : ι) : disjointWeight p i ∈ Set.Icc 0 1 := by
  have h := prod_complements_mem_unitInterval p hp (univ.filter (· < i))
  exact ⟨mul_nonneg (hp i).1 h.1, (mul_le_of_le_one_right (hp i).1 h.2).trans (hp i).2⟩

theorem sum_disjointWeight_le_one (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ∑ i, disjointWeight p i ≤ 1 := by
  have h := (prod_complements_mem_unitInterval p hp univ).1
  rw [prod_one_sub_ordered] at h
  exact sub_nonneg.mp h

omit [Fintype ι] in
private theorem one_sub_prod_complements_le_sum (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (s : Finset ι) :
    1 - ∏ j ∈ s, (1 - p j) ≤ ∑ j ∈ s, p j := by
  rw [prod_one_sub_ordered, sub_sub_cancel]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp i).1
    (prod_complements_mem_unitInterval p hp _).2

/-- The error for a single output is at most the sum of all the input errors
when at most one exact indicator is nonzero. -/
theorem disjointWeight_error_le (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (P : ι → Prop) [DecidablePred P] (hP : ∀ i j, P i → P j → i = j) (i : ι) :
    |disjointWeight p i - (if P i then 1 else 0)| ≤
      ∑ j, |p j - (if P j then 1 else 0)| := by
  let s := univ.filter (· < i)
  have hprod := prod_complements_mem_unitInterval p hp s
  have hwi : disjointWeight p i ≤ p i := mul_le_of_le_one_right (hp i).1 hprod.2
  have hnmem : i ∉ s := by simp [s]
  by_cases hi : P i
  · rw [ite_eq_left hi, abs_of_nonpos (sub_nonpos.mpr (hwi.trans (hp i).2))]
    have hsum : ∑ j ∈ s, |p j - (if P j then 1 else 0)| = ∑ j ∈ s, p j := by
      apply sum_congr rfl
      intro j hj
      have hji : j < i := (mem_filter.mp hj).2
      have hfalse : ¬ P j := fun hj' => hji.ne (hP j i hj' hi)
      simp [hfalse, abs_of_nonneg (hp j).1]
    have hrest := one_sub_prod_complements_le_sum p hp s
    have hbound : 1 - disjointWeight p i ≤ (1 - p i) + ∑ j ∈ s, p j := by
      change 1 - p i * (∏ j ∈ s, (1 - p j)) ≤ _
      linarith [mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr hprod.2)]
    have hlocal : -(disjointWeight p i - 1) ≤
        ∑ j ∈ insert i s, |p j - (if P j then 1 else 0)| := by
      rw [sum_insert hnmem, hsum, ite_eq_left hi, abs_of_nonpos (sub_nonpos.mpr (hp i).2)]
      linarith
    exact hlocal.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))
  · rw [ite_eq_right hi, sub_zero, abs_of_nonneg (disjointWeight_mem_unitInterval p hp i).1]
    have h := single_le_sum (f := fun j => |p j - (if P j then 1 else 0)|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    exact hwi.trans (by simpa [hi, abs_of_nonneg (hp i).1] using h)

/-- On any finite sample space the new mean absolute error is bounded by the
sum of the input mean absolute errors. -/
theorem disjointWeight_mean_error_le [Fintype X] (p : ι → X → ℝ)
    (hp : ∀ i x, p i x ∈ Set.Icc 0 1) (P : ι → X → Prop) [∀ i, DecidablePred (P i)]
    (hP : ∀ x i j, P i x → P j x → i = j) (i : ι) :
    (Fintype.card X : ℝ)⁻¹ * (∑ x, |disjointWeight (fun j => p j x) i -
      (if P i x then 1 else 0)|) ≤
      ∑ j, (Fintype.card X : ℝ)⁻¹ * ∑ x, |p j x - (if P j x then 1 else 0)| := by
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun x _ => disjointWeight_error_le _ (fun j => hp j x) _ (hP x) i

/-- Sequential disjointization preserves finite Fourier support on the circle. -/
theorem disjointWeight_expansion (p : ι → UnitAddCircle → ℝ) (coeff : ι → ℤ →₀ ℂ)
    (heval : ∀ i x, (p i x : ℂ) = ∑ k ∈ (coeff i).support, coeff i k * fourier k x)
    (i : ι) : ∃ c : ℤ →₀ ℂ, ∀ x : UnitAddCircle,
      (disjointWeight (fun j => p j x) i : ℂ) = ∑ k ∈ c.support, c k * fourier k x := by
  classical
  let G (j : ι) : C(UnitAddCircle, ℂ) := (coeff j).sum (fun k a => a • fourier k)
  have hG (j : ι) : G j ∈ fourierSubalgebra (T := 1) := by
    change G j ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule
    rw [fourierSubalgebra_coe]
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨coeff j, rfl⟩
  have hval (j : ι) (x : UnitAddCircle) : G j x = (p j x : ℂ) := by
    rw [heval]
    simp [G, Finsupp.sum]
  let g := G i * ∏ j ∈ univ.filter (· < i), (1 - G j)
  have hg : g ∈ (fourierSubalgebra (T := 1)).toSubalgebra :=
    fourierSubalgebra.mul_mem (hG i) (fourierSubalgebra.toSubalgebra.prod_mem fun j _ =>
      fourierSubalgebra.sub_mem fourierSubalgebra.one_mem (hG j))
  have hspan : g ∈ Submodule.span ℂ (Set.range (fourier (T := 1))) := by
    rw [← fourierSubalgebra_coe]
    exact hg
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨c, fun x => ?_⟩
  have hx := congrArg (fun f : C(UnitAddCircle, ℂ) => f x) hc
  simpa [g, disjointWeight, Finsupp.sum, ContinuousMap.prod_apply, hval] using hx.symm

end Erdos361
