module

public import Erdos361.Certificates.Cert6B.Checker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the order-nine dual checker -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Cert6B

/-- Check that all slots of a row are among its mass variables. -/
private theorem slots_mem {Q : Finset ℕ} {row : Row} (h : rowOK Q row = true) :
    ∀ r ∈ row.slots, r ∈ insert 0 Q := by
  cases row with
  | cap r => simpa [rowOK, Row.slots] using h
  | word w =>
    simp only [rowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (h.2 r hr)

/-- The kernel right side has the same value as the real row. -/
private theorem real_word_rhs (h : ℕ) :
    ((26 + (33 * h - 78) : ℕ) : ℝ) / 78 = 1 / 3 + max 0 ((h : ℝ) * (11 / 26) - 1) := by
  by_cases hs : 78 ≤ 33 * h
  · rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_mul]
    have hh : (78 : ℝ) ≤ 33 * h := by exact_mod_cast hs
    rw [max_eq_right (by linarith)]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hs)]
    have hh : (33 : ℝ) * h ≤ 78 := by exact_mod_cast (le_of_not_ge hs)
    rw [max_eq_left (by linarith)]
    norm_num

/-- Soundness of a checked cap or target word. -/
private theorem rowOK_sound {Q : Finset ℕ} {row : Row} (h : rowOK Q row = true)
    {m : ℕ → ℝ} (hm : ReceiverRows Q m) :
    (row.slots.map m).sum ≤ (row.rhs : ℝ) / 78 := by
  cases row with
  | cap r =>
    by_cases hr : r = 0
    · subst r
      have hcap := hm.2.1
      norm_num [Row.slots, Row.rhs] at hcap ⊢
      exact hcap
    · have hmem : r ∈ Q := by simpa [rowOK, hr] using h
      have hcap := hm.2.2.1 r hmem
      norm_num [Row.slots, Row.rhs, hr] at hcap ⊢
      exact hcap
  | word w =>
    simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    simpa only [Row.rhs, Row.slots, List.map_cons, List.sum_cons, real_word_rhs] using
      hm.2.2.2 w h.1.1.1 h.1.1.2 h.1.2 h.2

/-- Count the slots of a checked row by their labels. -/
private theorem sum_slots {Q : Finset ℕ} {row : Row} (h : rowOK Q row = true) (m : ℕ → ℝ) :
    ∑ r ∈ insert 0 Q, (row.slots.count r : ℝ) * m r = (row.slots.map m).sum := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro r hr
    exact slots_mem h r (List.mem_toFinset.mp hr)
  · intro r _ hr
    simp [List.count_eq_zero.mpr (fun hr' => hr (List.mem_toFinset.mpr hr'))]

/-- Sum the weighted coefficients first by label, then by row. -/
private theorem sum_load (Q : Finset ℕ) (rows : List WeightedRow) (m : ℕ → ℝ) :
    ∑ r ∈ insert 0 Q, (load rows r : ℝ) * m r =
      (rows.map fun (row, w) => (w : ℝ) * ∑ r ∈ insert 0 Q, (row.slots.count r : ℝ) * m r).sum := by
  induction rows with
  | nil => simp [load]
  | cons entry rows ih =>
    obtain ⟨row, w⟩ := entry
    have hstep (r : ℕ) : load ((row, w) :: rows) r = w * row.slots.count r + load rows r := rfl
    simp only [hstep, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, add_mul,
      Finset.sum_add_distrib, ih, Finset.mul_sum, mul_assoc]

/-- The weighted checked rows bound the sum of the zero and positive-label masses. -/
theorem dualOK_sound {Q : Finset ℕ} {rows : List WeightedRow} {m : ℕ → ℝ}
    (h : dualOK Q rows = true) (hm : ReceiverRows Q m) :
    ∑ r ∈ insert 0 Q, m r ≤ 94 / 117 := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  have hcost : (((rows.map fun (r, w) => w * r.rhs).sum : ℕ) : ℝ) ≤ 752 := by exact_mod_cast h.2
  have hcast : (((rows.map fun (r, w) => w * r.rhs).sum : ℕ) : ℝ) =
      (rows.map fun (r, w) => (w : ℝ) * ((r.rhs : ℝ) / 78)).sum * 78 := by
    clear h hcost hm
    induction rows with
    | nil => simp
    | cons entry rows ih =>
      obtain ⟨r, w⟩ := entry
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]
      ring
  rw [hcast] at hcost
  have hweighted : 12 * (∑ r ∈ insert 0 Q, m r) ≤
      (rows.map fun (row, w) => (w : ℝ) * ((row.rhs : ℝ) / 78)).sum := by
    calc
      _ ≤ ∑ r ∈ insert 0 Q, (load rows r : ℝ) * m r := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast h.1.2 r hr) (hm.1 r)
      _ ≤ _ := by
        rw [sum_load]
        apply List.sum_le_sum fun entry he => ?_
        obtain ⟨r, w⟩ := entry
        change (w : ℝ) * (∑ j ∈ insert 0 Q, (r.slots.count j : ℝ) * m j) ≤ (w : ℝ) * ((r.rhs : ℝ) / 78)
        rw [sum_slots (h.1.1 (r, w) he) m]
        exact mul_le_mul_of_nonneg_left (rowOK_sound (h.1.1 (r, w) he) hm) (Nat.cast_nonneg _)
  linarith only [hcost, hweighted]

end Erdos361.Certificates.Cert6B
