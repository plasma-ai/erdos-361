module

public import Erdos361.Certificates.Cert6A.Checker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the prime ramp checker -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6A

/-- Interpret one kernel sum as a list sum over the reals. -/
private theorem val_sum (f : WeightedRow → NQ) (rows : List WeightedRow) :
    ((sum f rows).val : ℝ) = (rows.map fun r => ((f r).val : ℝ)).sum := by
  induction rows with
  | nil => simp [sum, NQ.val_ofNat]
  | cons row rows ih => simp [sum, NQ.val_add, ih]

/-- Interpret the weighted count of one coefficient in the kernel sum. -/
private theorem val_load (indices : Row → List ℕ) (rows : List WeightedRow) (j : ℕ) :
    ((sum (fun (r, w) => NQ.nsmul ((indices r).count j) w) rows).val : ℝ) =
      (rows.map fun (r, w) => (w.val : ℝ) * ((indices r).count j : ℝ)).sum := by
  simp only [val_sum, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, mul_comm]

/-- A list of rank slots can be counted by its multiplicities. -/
private theorem sum_count (v : ℕ → ℝ) (J : ℕ) (rs : List ℕ)
    (hrs : ∀ j ∈ rs, j < J) :
    (∑ j ∈ Finset.range J, (rs.count j : ℝ) * v j) = (rs.map v).sum := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (hrs j (List.mem_toFinset.mp hj))
  · intro j _ hj
    simp [List.count_eq_zero.mpr (fun h => hj (List.mem_toFinset.mpr h))]

/-- A checked row holds for every vector of ranks satisfying the physical rank inequalities. -/
private theorem rowOK_sound {p J : ℕ} {row : Row} (h : rowOK p J row = true)
    {v : ℕ → ℝ} (hv : RankRows p J v) :
    (row.rhs : ℝ) ≤ ∑ j ∈ Finset.range J,
      ((row.pos.count j : ℝ) - (row.neg.count j : ℝ)) * v j := by
  cases row with
  | word rs =>
    simp only [rowOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at h
    have hsum : rs.foldr (fun j n => j.succ + n) 0 = (rs.map Nat.succ).sum := by
      clear h
      induction rs with
      | nil => rfl
      | cons j rs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
    simpa [Row.rhs, Row.pos, Row.neg, sum_count v J rs h.1.2] using
      hv.2.2 rs h.1.1 h.1.2 (hsum ▸ h.2)
  | order i j =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    simp only [Row.rhs, Row.pos, Row.neg, Nat.cast_zero, sub_mul, Finset.sum_sub_distrib]
    rw [sum_count v J [j] (by simpa using h.2),
      sum_count v J [i] (by simpa using h.1.trans_lt h.2)]
    simpa using sub_nonneg.mpr (hv.2.1 i j h.1 h.2)

/-- A checked prime-rank dual proves the triangular lower bound. -/
theorem dualOK_sound {p J : ℕ} {rows : List WeightedRow} {v : ℕ → ℝ}
    (h : dualOK p J rows = true) (hv : RankRows p J v) :
    ((rankBound p J).val : ℝ) ≤ ∑ j ∈ Finset.range J, v j := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff,
    List.mem_range] at h
  let w (r : WeightedRow) : ℝ := r.2.val
  let c (r : WeightedRow) (j : ℕ) : ℝ := (r.1.pos.count j : ℝ) - (r.1.neg.count j : ℝ)
  have hload (j : ℕ) (hj : j < J) : (rows.map fun r => w r * c r j).sum ≤ 1 := by
    have hq := h.1.2 j hj
    have hr : ((sum (fun (r, w) => NQ.nsmul (r.pos.count j) w) rows).val : ℝ) ≤
        ((NQ.add (NQ.ofNat 1) (sum (fun (r, w) => NQ.nsmul (r.neg.count j) w) rows)).val : ℝ) := by
      exact_mod_cast hq
    rw [NQ.val_add, Rat.cast_add, val_load, val_load, NQ.val_ofNat, Rat.cast_natCast,
      Nat.cast_one] at hr
    have hs : (rows.map fun r => w r * c r j).sum =
        (rows.map fun r => w r * (r.1.pos.count j : ℝ)).sum -
          (rows.map fun r => w r * (r.1.neg.count j : ℝ)).sum := by
      clear hr hq h
      induction rows with
      | nil => simp
      | cons row rows ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        dsimp [w, c]
        ring
    rw [hs]
    exact sub_le_iff_le_add.mpr (by linarith only [hr])
  have hbound : ((rankBound p J).val : ℝ) ≤ (rows.map fun r => w r * (r.1.rhs : ℝ)).sum := by
    have hr : ((rankBound p J).val : ℝ) ≤
        ((sum (fun (r, w) => NQ.nsmul r.rhs w) rows).val : ℝ) := by exact_mod_cast h.2
    simpa only [val_sum, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, w, mul_comm] using hr
  refine hbound.trans ?_
  calc
    _ ≤ (rows.map fun r => w r * ∑ j ∈ Finset.range J, c r j * v j).sum := by
      exact List.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
        (rowOK_sound (h.1.1 r hr) hv) (by dsimp [w]; exact_mod_cast r.2.val_nonneg)
    _ = ∑ j ∈ Finset.range J, (rows.map fun r => w r * c r j).sum * v j :=
        (sum_load_mul rows J w c v).symm
    _ ≤ ∑ j ∈ Finset.range J, v j := Finset.sum_le_sum fun j hj => by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hload j (Finset.mem_range.mp hj))
          (hv.1 j (Finset.mem_range.mp hj))

/-- A checked endpoint bounds the original affine expression. -/
theorem endpointOK_sound {p J : ℕ} {s w B : NQ} (h : endpointOK p J s w B = true) :
    ((J : ℝ) + 1) * s.val - (rankBound p J).val + ((rankBound p J).val - 1) * w.val
      ≤ (p : ℝ) * B.val := by
  rw [endpointOK, NQ.le_iff, NQ.val_add, NQ.val_nsmul, NQ.val_mul, NQ.val_add,
    NQ.val_add, NQ.val_nsmul] at h
  have h' : ((J + 1 : ℕ) : ℝ) * s.val + (rankBound p J).val * (w.val : ℝ) ≤
      (p : ℝ) * B.val + (rankBound p J).val + w.val := by exact_mod_cast h
  push_cast at h'
  linarith only [h']

end Erdos361.Certificates.Cert6A
