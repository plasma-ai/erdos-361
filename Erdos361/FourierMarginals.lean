module

public import Erdos361.FourierCounts
import Mathlib.Tactic.FieldSimp

/-!
# Uniform marginals of cyclic zero-sum tuples

Once one coordinate is fixed, a different coordinate is determined by all
remaining entries. Thus each value of the fixed coordinate occurs equally
often, and changing a factor costs at most its average absolute error.
-/

public section

namespace Erdos361

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]

private theorem sum_eval_coordinate [DecidableEq ι] (j : ι) (w : ZMod n → ℝ) :
    (∑ x : ι → ZMod n, w (x j)) = (n : ℝ) ^ (Fintype.card ι - 1) * ∑ y, w y := by
  classical
  let e := Equiv.funSplitAt j (ZMod n)
  change (∑ x, (fun p : ZMod n × ({i // i ≠ j} → ZMod n) => w p.1) (e x)) = _
  rw [e.sum_comp (fun p => w p.1), Fintype.sum_prod_type, mul_sum]
  simp [Fintype.card_subtype_compl, ZMod.card, nsmul_eq_mul]

/-- With at least two coordinates, fixing one value in a zero-sum tuple
leaves exactly `n^(card ι - 2)` choices. -/
theorem sum_zeroSum_coordinate (hcard : 2 ≤ Fintype.card ι) (j : ι) (w : ZMod n → ℝ) :
    (∑ x : ι → ZMod n, if ∑ i, x i = 0 then w (x j) else 0) =
      (n : ℝ) ^ (Fintype.card ι - 2) * ∑ y, w y := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨k, hkj⟩ := exists_ne j
  let j' : {i : ι // i ≠ k} := ⟨j, hkj.symm⟩
  let e := Equiv.funSplitAt k (ZMod n)
  let term (p : ZMod n × ({i // i ≠ k} → ZMod n)) : ℝ :=
    if p.1 + ∑ a, p.2 a = 0 then w (p.2 j') else 0
  calc
    _ = ∑ x, term (e x) := by
      apply sum_congr rfl
      intro x _
      change (if ∑ i, x i = 0 then w (x j) else 0) =
        (if x k + ∑ i : {a // a ≠ k}, x i.val = 0 then w (x j) else 0)
      rw [Fintype.sum_eq_add_sum_subtype_ne x k]
    _ = ∑ p, term p := e.sum_comp term
    _ = ∑ y : {i // i ≠ k} → ZMod n, w (y j') := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [term, add_eq_zero_iff_eq_neg]
    _ = _ := by
      simpa [Fintype.card_subtype_compl, Nat.sub_sub] using sum_eval_coordinate j' w

/-- Changing one factor costs at most its mean absolute change on the cyclic group. -/
theorem zeroSumCount_replace_one_l1 (j : ι) (hk : 2 ≤ Fintype.card ι)
    (f g : ι → ZMod n → ℂ) (heq : ∀ i ≠ j, f i = g i)
    (hf : ∀ i ≠ j, ∀ x, ‖f i x‖ ≤ 1) :
    ‖zeroSumCount f - zeroSumCount g‖ ≤ (n : ℝ)⁻¹ * ∑ y, ‖f j y - g j y‖ := by
  classical
  have hterm (x : ι → ZMod n) :
      ‖(∏ i, f i (x i)) - ∏ i, g i (x i)‖ ≤ ‖f j (x j) - g j (x j)‖ := by
    let s := (Finset.univ : Finset ι).erase j
    have hrest : (∏ i ∈ s, g i (x i)) = ∏ i ∈ s, f i (x i) :=
      prod_congr rfl fun i hi => by rw [heq i (mem_erase.mp hi).1]
    rw [← mul_prod_erase univ (fun i => f i (x i)) (mem_univ j),
      ← mul_prod_erase univ (fun i => g i (x i)) (mem_univ j)]
    change ‖f j (x j) * (∏ i ∈ s, f i (x i)) - g j (x j) * ∏ i ∈ s, g i (x i)‖ ≤ _
    rw [hrest, ← sub_mul, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (s.norm_prod_le _).trans <| prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i hi => hf i (mem_erase.mp hi).1 _)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hscale : ((n : ℝ)⁻¹ ^ Fintype.card ι * n) * (n : ℝ) ^ (Fintype.card ι - 2) = (n : ℝ)⁻¹ := by
    conv_lhs => enter [1, 1, 2]; rw [show Fintype.card ι = (Fintype.card ι - 2) + 2 by omega]
    rw [pow_add, inv_pow, inv_pow]
    field_simp
  unfold zeroSumCount
  rw [← mul_sub, norm_mul, ← sum_sub_distrib]
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ ((n : ℝ)⁻¹ ^ Fintype.card ι * n) *
        ∑ x : ι → ZMod n, (if ∑ i, x i = 0 then ‖f j (x j) - g j (x j)‖ else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro x _
      split_ifs
      · exact hterm x
      · simp
    _ = _ := by rw [sum_zeroSum_coordinate hk j (fun y => ‖f j y - g j y‖), ← mul_assoc, hscale]

/-- Replacing unit-bounded factors changes the normalized count by at most
the sum of their mean absolute errors. -/
theorem norm_zeroSumCount_sub_le_sum_l1 (hk : 2 ≤ Fintype.card ι)
    (f g : ι → ZMod n → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1) (hg : ∀ j x, ‖g j x‖ ≤ 1) :
    ‖zeroSumCount f - zeroSumCount g‖ ≤ ∑ j, (n : ℝ)⁻¹ * ∑ y, ‖f j y - g j y‖ := by
  classical
  apply norm_sub_le_sum_of_piecewise
  intro s i hi
  have bound := zeroSumCount_replace_one_l1 i hk ((insert i s).piecewise f g) (s.piecewise f g)
    (fun j hji => by simp [Finset.piecewise, hji]) (fun j _ x => by
      by_cases hj : j ∈ insert i s
      · simpa [Finset.piecewise, hj] using hf j x
      · simpa [Finset.piecewise, hj] using hg j x)
  simpa [Finset.piecewise, hi] using bound

end Erdos361
