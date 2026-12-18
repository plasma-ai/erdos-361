module

public import Erdos361.Certificates.Cert6C.Checker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the finite prime-order receiver checker -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6C

private theorem cutoff_val : (cutoff.val : ℝ) = 11 / 26 := by norm_num [cutoff, NQ.val, NQ.den]

private theorem bound_val : (bound.val : ℝ) = 37 / 364 := by norm_num [bound, NQ.val, NQ.den]

private theorem denseZeroBound_val : (denseZeroBound.val : ℝ) = 11 / 26 - 1 / 13 := by
  norm_num [denseZeroBound, NQ.val, NQ.den]

private theorem cast_tsub (a b : NQ) : ((NQ.tsub a b).val : ℝ) = max 0 ((a.val : ℝ) - b.val) := by
  rw [NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, max_comm]

private theorem originalZeroBound_val (e : ℕ) (lo : NQ) :
    ((originalZeroBound e lo).val : ℝ) = if e = 11 then 11 / 26 - 1 / 13 else max 0 (11 / 26 - lo.val) := by
  by_cases h : e = 11 <;> simp [originalZeroBound, h, denseZeroBound_val, cast_tsub, cutoff_val]

private theorem cast_sum (f : WeightedRow → NQ) (rows : List WeightedRow) :
    ((sum f rows).val : ℝ) = (rows.map fun r => ((f r).val : ℝ)).sum := by
  induction rows with
  | nil => simp [sum, NQ.val_ofNat]
  | cons r rows ih => simp [sum, NQ.val_add, ih]

private theorem wordOK_spec {Q : List ℕ} {k : ℕ} {w : List ℕ} (h : wordOK Q k w = true) :
    k ≤ w.length ∧ w.length ≤ 8 ∧ (∀ r ∈ w, r ∈ Q) := by
  simp only [wordOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem slots_mem {allowDense : Bool} {e : ℕ} {T Q : List ℕ} {row : Row}
    (h : rowOKAt allowDense e T Q row = true) :
    ∀ r ∈ row.slots, r ∈ 0 :: Q := by
  cases row with
  | cap r => simpa [rowOKAt, Row.slots] using h
  | tail w =>
    simp only [rowOKAt, Bool.and_eq_true] at h
    have hw := (wordOK_spec h.1).2.2
    exact fun r hr => List.mem_cons_of_mem 0 (hw r hr)
  | deficit w =>
    simp only [rowOKAt, Bool.and_eq_true] at h
    have hw := (wordOK_spec h.1).2.2
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem 0 (hw r hr)
  | receiver w =>
    cases w with
    | nil => simp [rowOKAt] at h
    | cons r w =>
      simp only [rowOKAt, Bool.and_eq_true] at h
      have hw := (wordOK_spec h.1.1).2.2
      exact fun t ht => List.mem_cons_of_mem 0 (hw t ht)
  | denseZero => simp [Row.slots]

private theorem cap_le {e : ℕ} {T Q : List ℕ} {s lo C zeroBound : NQ} {m : ℕ → ℝ}
    (hm : ReceiverRows e T Q s.val lo.val C.val zeroBound.val m) {r : ℕ} (hr : r ∈ 0 :: Q) :
    m r ≤ (NQ.tsub s lo).val := by
  rw [cast_tsub]
  exact (hm.cap r hr).trans (le_max_right _ _)

private theorem rowOK_sound {allowDense : Bool} {e : ℕ} {T Q : List ℕ} {s lo C zeroBound : NQ}
    {row : Row} {m : ℕ → ℝ}
    (h : rowOKAt allowDense e T Q row = true) (hm : ReceiverRows e T Q s.val lo.val C.val zeroBound.val m) :
    (row.slots.map m).sum ≤ (rhsAt s lo C zeroBound row).val := by
  cases row with
  | cap r =>
    have hr : r ∈ 0 :: Q := by simpa [rowOKAt] using h
    simpa only [Row.slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rhsAt]
      using cap_le hm hr
  | tail w =>
    simp only [rowOKAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1
    refine (hm.tail w hmin hmax hmem h.2).trans ?_
    simp only [rhsAt, cast_tsub, NQ.val_add, Rat.cast_add, NQ.val_nsmul, Rat.cast_mul,
      Rat.cast_natCast, NQ.val_ofNat, Nat.cast_one, Rat.cast_one]
    refine le_trans ?_ (le_max_right _ _)
    linarith
  | deficit w =>
    simp only [rowOKAt, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1
    simpa only [Row.slots, List.map_cons, List.sum_cons, rhsAt, cast_tsub, NQ.val_add,
      Rat.cast_add, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, NQ.val_ofNat,
      Nat.cast_one, Rat.cast_one] using hm.deficit w hmin hmax hmem h.2
  | receiver w =>
    cases w with
    | nil => simp [rowOKAt] at h
    | cons r w =>
      simp only [rowOKAt, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
      obtain ⟨hmin, hmax, hmem⟩ := wordOK_spec h.1.1
      have hlength : (1 : ℕ) ≤ (r :: w).length := by omega
      have hcast : (((r :: w).length - 1 : ℕ) : ℝ) = ((r :: w).length : ℝ) - 1 := by
        rw [Nat.cast_sub hlength, Nat.cast_one]
      refine (hm.receiver r w hmin hmax hmem h.1.2 h.2).trans ?_
      simp only [rhsAt, cast_tsub, NQ.val_add, Rat.cast_add, NQ.val_nsmul, Rat.cast_mul,
        Rat.cast_natCast, NQ.val_ofNat, Nat.cast_one, Rat.cast_one, hcast, sub_add_eq_sub_sub]
      refine le_trans ?_ (le_max_right _ _)
      linarith
  | denseZero =>
    simpa only [Row.slots, rhsAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using hm.denseZero

private theorem sum_slots {allowDense : Bool} {e : ℕ} {T Q : List ℕ} {row : Row}
    (h : rowOKAt allowDense e T Q row = true)
    (m : ℕ → ℝ) :
    ∑ r ∈ insert 0 Q.toFinset, (row.slots.count r : ℝ) * m r = (row.slots.map m).sum := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro r hr
    rw [← List.toFinset_cons]
    exact List.mem_toFinset.mpr (slots_mem h r (List.mem_toFinset.mp hr))
  · intro r _ hr
    simp [List.count_eq_zero.mpr (fun hr' => hr (List.mem_toFinset.mpr hr'))]

private theorem sum_load (D : Finset ℕ) (rows : List WeightedRow) (m : ℕ → ℝ) :
    ∑ r ∈ D, (rows.map fun (p, w) => (w.val : ℝ) * (p.slots.count r : ℝ)).sum * m r =
      (rows.map fun (p, w) => (w.val : ℝ) * ∑ r ∈ D, (p.slots.count r : ℝ) * m r).sum := by
  induction rows with
  | nil => simp
  | cons entry rows ih =>
    obtain ⟨r, w⟩ := entry
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum, mul_assoc]

/-- Every checked branch bounds the full sum of its positive labels and label zero. -/
theorem branchOKAt_sound {e : ℕ} {T Q : List ℕ} {s lo C zeroBound budget : NQ}
    {rows : List WeightedRow} {allowDense : Bool} {m : ℕ → ℝ}
    (h : branchOKAt e T Q s lo C zeroBound budget rows allowDense = true)
    (hm : ReceiverRows e T Q s.val lo.val C.val zeroBound.val m) :
    ∑ r ∈ insert 0 Q.toFinset, m r ≤ (e : ℝ) * budget.val := by
  by_cases hnil : rows.isEmpty = true
  · have hp := h
    simp only [branchOKAt, hnil, ite_true, NQ.le_iff, NQ.val_nsmul] at hp
    have hcost : ((Q.length + 1 : ℕ) : ℝ) * (NQ.tsub s lo).val ≤ (e : ℝ) * budget.val := by
      exact_mod_cast hp
    have hn : (0 : ℝ) ≤ (NQ.tsub s lo).val := by exact_mod_cast NQ.val_nonneg _
    have hc : ((insert 0 Q.toFinset).card : ℝ) ≤ ((Q.length + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (insert 0 Q.toFinset).card ≤ Q.length + 1 from by
        rw [← List.toFinset_cons]
        exact List.toFinset_card_le _)
    calc
      _ ≤ ∑ r ∈ insert 0 Q.toFinset, ((NQ.tsub s lo).val : ℝ) := Finset.sum_le_sum fun r hr => by
        rw [← List.toFinset_cons, List.mem_toFinset] at hr
        exact cap_le hm hr
      _ = ((insert 0 Q.toFinset).card : ℝ) * (NQ.tsub s lo).val := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hn).trans hcost
  · have hfalse : rows.isEmpty = false := Bool.eq_false_of_not_eq_true hnil
    simp only [branchOKAt, hfalse, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true,
      NQ.le_iff] at h
    have hcost : ((sum (fun (r, w) => NQ.mul w (rhsAt s lo C zeroBound r)) rows).val : ℝ) ≤
        ((NQ.nsmul e budget).val : ℝ) := by exact_mod_cast h.2
    rw [cast_sum, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] at hcost
    have hload (r : ℕ) (hr : r ∈ insert 0 Q.toFinset) :
        1 ≤ (rows.map fun (p, w) => (w.val : ℝ) * (p.slots.count r : ℝ)).sum := by
      rw [← List.toFinset_cons, List.mem_toFinset] at hr
      have h' : ((NQ.ofNat 1).val : ℝ) ≤ ((sum (fun (p, w) => NQ.nsmul (p.slots.count r) w) rows).val : ℝ) := by
        exact_mod_cast h.1.2 r hr
      simpa only [NQ.val_ofNat, Nat.cast_one, cast_sum, NQ.val_nsmul, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_one, mul_comm] using h'
    calc
      _ ≤ ∑ r ∈ insert 0 Q.toFinset,
          (rows.map fun (p, w) => (w.val : ℝ) * (p.slots.count r : ℝ)).sum * m r :=
        Finset.sum_le_sum fun r hr => by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hload r hr) (hm.nonneg r)
      _ = (rows.map fun (p, w) => (w.val : ℝ) * ∑ r ∈ insert 0 Q.toFinset, (p.slots.count r : ℝ) * m r).sum :=
        sum_load _ rows m
      _ ≤ (rows.map fun (p, w) => (w.val : ℝ) * ((rhsAt s lo C zeroBound p).val : ℝ)).sum := by
        apply List.sum_le_sum fun entry he => ?_
        obtain ⟨p, w⟩ := entry
        have hp := h.1.1 (p, w) he
        change (w.val : ℝ) * (∑ j ∈ insert 0 Q.toFinset, (p.slots.count j : ℝ) * m j) ≤
          (w.val : ℝ) * (rhsAt s lo C zeroBound p).val
        rw [sum_slots hp m]
        exact mul_le_mul_of_nonneg_left (rowOK_sound hp hm) (by exact_mod_cast w.val_nonneg)
      _ ≤ _ := by simpa only [NQ.val_mul, Rat.cast_mul] using hcost

/-- The receiver table gives the benchmark `37/364` at cutoff `11/26`. -/
theorem branchOK_sound {e : ℕ} {T Q : List ℕ} {lo C : NQ} {rows : List WeightedRow} {m : ℕ → ℝ}
    (h : branchOK e T Q lo C rows = true) (hm : OldRows e T Q lo.val C.val m) :
    ∑ r ∈ insert 0 Q.toFinset, m r ≤ (e : ℝ) * (37 / 364) := by
  have hm' : ReceiverRows e T Q cutoff.val lo.val C.val (originalZeroBound e lo).val m := by
    rw [cutoff_val, originalZeroBound_val]
    by_cases he : e = 11 <;> simpa [OldRows, he] using hm
  simpa only [bound_val] using branchOKAt_sound h hm'

end Erdos361.Certificates.Cert6C
