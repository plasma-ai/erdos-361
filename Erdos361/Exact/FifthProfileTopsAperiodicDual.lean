module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict costs for the fifth-band onset bounds -/

@[expose] public section

namespace Erdos361.Reciprocal.FifthAperiodic

open Certificates Certificates.Band5Onset
open Certificates.Band5Transport (Column columns)

/-- The original tree check validates the rows and column loads.
At every feasible leaf require strict slack in the cost as well. -/
def strictTree (d : ℕ) : Tree → Bool
  | .dual empty scale rows =>
    decide ((rows.map fun t => (t.2 : ℤ) * t.1.bound d).sum <
      if empty then 0 else (d : ℤ) * scale)
  | .split _ left right => strictTree d left && strictTree d right

/-- Multiplying the strict cost by the common denominator, the
weighted rows dominate the sum of the mass columns. -/
private theorem strict_dual {d b r : ℕ} {A sparse dense : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {empty : Bool} {scale : ℕ} {dual : Dual}
    (hc : dualOK d b r A sparse dense empty scale dual = true)
    (hlt : strictTree d (.dual empty scale dual) = true)
    (hp : Physical d b r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i) :
    (A.map m).sum < (d : ℝ) / 42 := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hc
  let F := (columns A).toFinset
  let v := value a m z
  let w (t : Row × ℕ) : ℝ := t.2
  let c (t : Row × ℕ) (j : Column) : ℝ := coeff (t.1.terms d A) j
  let rhs (t : Row × ℕ) : ℝ := t.1.bound d
  have hpos : ∀ j ∈ A.map Column.mass, j ∈ F := by
    intro j hj
    simp only [F, List.mem_toFinset, columns, List.mem_cons, List.mem_append]
    exact Or.inl (Or.inr hj)
  have hcost : ∑ j ∈ F, (dual.map fun t => w t * c t j).sum * v j ≤
      (dual.map fun t => w t * rhs t).sum := by
    rw [sum_load_mul_finset dual F w c v]
    apply List.sum_le_sum
    intro t ht
    obtain ⟨⟨hrow, hp'⟩, hn'⟩ := hc.1.1.2 t ht
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hdot := sum_coeff v (t.1.terms d A) F
      (fun i hi => List.mem_toFinset.mpr (hp' i hi))
      (fun i hi => List.mem_toFinset.mpr (hn' i hi))
    simpa only [c, rhs, hdot] using row_sound hp hsp hde hrow
  have hload (j : Column) (hj : j ∈ F) :
      (if empty then 0 else (scale : ℝ) * ((A.map Column.mass).count j : ℝ)) ≤
        (dual.map fun t => w t * c t j).sum := by
    have hq := hc.1.2 j (List.mem_toFinset.mp hj)
    have hr := (Int.cast_le (R := ℝ)).mpr hq
    cases empty <;> simpa [cast_sum, w, c, Function.comp_def] using hr
  have h := Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hload j hj) (value_nonneg hp j (List.mem_toFinset.mp hj))
  have ht := h.trans hcost
  have hsc := hc.1.1.1
  have hreal : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hsc
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ite_false, mul_assoc, ← Finset.mul_sum,
      sum_count v (A.map Column.mass) F hpos, v, sum_mass] at ht
    simp only [strictTree, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hlt
    have hbound : (dual.map fun t => w t * rhs t).sum < (d : ℝ) * scale := by
      simpa [cast_sum, w, rhs, Function.comp_def] using (Int.cast_lt (R := ℝ)).mpr hlt
    have hh := ht.trans_lt hbound
    rw [mul_comm (d : ℝ), mul_lt_mul_iff_right₀ hreal] at hh
    linarith
  | true =>
    simp only [ite_true, zero_mul, Finset.sum_const_zero] at ht
    simp only [strictTree, ite_true, decide_eq_true_eq] at hlt
    have hbound : (dual.map fun t => w t * rhs t).sum < 0 := by
      simpa [cast_sum, w, rhs, Function.comp_def] using (Int.cast_lt (R := ℝ)).mpr hlt
    exact False.elim (not_lt_of_ge ht hbound)

/-- Every branch has a strict upper bound. -/
theorem strict_tree_sound {d b r : ℕ} {A sparse dense : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {tree : Tree} (hc : treeOK d b r A sparse dense tree = true)
    (hlt : strictTree d tree = true) (hp : Physical d b r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i) :
    (A.map m).sum < (d : ℝ) / 42 := by
  induction tree generalizing sparse dense with
  | dual empty scale rows => exact strict_dual hc hlt hp hsp hde
  | split i left right ihl ihr =>
    simp only [treeOK, strictTree, Bool.and_eq_true] at hc hlt
    by_cases hi : 2 * m i ≤ u
    · apply ihl hc.1.2 hlt.1 _ hde
      simpa [List.mem_cons, forall_eq_or_imp, hi] using hsp
    · apply ihr hc.2 hlt.2 hsp
      simpa [List.mem_cons, forall_eq_or_imp, lt_of_not_ge hi] using hde

end Erdos361.Reciprocal.FifthAperiodic
