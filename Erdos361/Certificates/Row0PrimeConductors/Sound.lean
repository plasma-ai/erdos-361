module

public import Erdos361.Certificates.Row0PrimeConductors.Checker
import Erdos361.Certificates.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the row-zero prime conductor checker -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row0PrimeConductors

/-- Interpret one kernel sum as a list sum over the reals. -/
private theorem val_sum (f : WeightedWord → NQ) (rows : List WeightedWord) :
    ((sum f rows).val : ℝ) = (rows.map fun r => ((f r).val : ℝ)).sum := by
  induction rows with
  | nil => simp [sum, NQ.val_ofNat]
  | cons row rows ih => simp [sum, NQ.val_add, ih]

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

/-- A checked word holds for every rank vector satisfying the rank-word rows. -/
private theorem wordOK_sound {p J : ℕ} {rs : List ℕ} (h : wordOK p J rs = true)
    {v : ℕ → ℝ} (hv : WordRows p J v) :
    1 ≤ ∑ j ∈ Finset.range J, (rs.count j : ℝ) * v j := by
  simp only [wordOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.add_eq] at h
  have hsum : rs.foldr (fun j n => j.succ + n) 0 = (rs.map Nat.succ).sum := by
    clear h
    induction rs with
    | nil => rfl
    | cons j rs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
  rw [sum_count v J rs h.1.2]
  exact hv.2 rs h.1.1 h.1.2 (hsum ▸ h.2)

/-- A checked dual proves its claimed rank lower bound. -/
theorem dualOK_sound {p J : ℕ} {L : NQ} {rows : List WeightedWord} {v : ℕ → ℝ}
    (h : dualOK p J L rows = true) (hv : WordRows p J v) :
    (L.val : ℝ) ≤ ∑ j ∈ Finset.range J, v j := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, NQ.le_iff, List.mem_range] at h
  let w (r : WeightedWord) : ℝ := r.2.val
  let c (r : WeightedWord) (j : ℕ) : ℝ := (r.1.count j : ℝ)
  have hload (j : ℕ) (hj : j < J) : (rows.map fun r => w r * c r j).sum ≤ 1 := by
    have hr : ((sum (fun (rs, w) => NQ.nsmul (rs.count j) w) rows).val : ℝ) ≤
        ((NQ.ofNat 1).val : ℝ) := by exact_mod_cast h.1.2 j hj
    simpa only [val_sum, NQ.val_nsmul, NQ.val_ofNat, Rat.cast_mul, Rat.cast_natCast,
      Nat.cast_one, Rat.cast_one, w, c, mul_comm] using hr
  have hbound : (L.val : ℝ) ≤ (rows.map fun r => w r * 1).sum := by
    have hr : (L.val : ℝ) ≤ ((sum (fun r => r.2) rows).val : ℝ) := by exact_mod_cast h.2
    simpa only [val_sum, mul_one, w] using hr
  refine hbound.trans ?_
  calc
    _ ≤ (rows.map fun r => w r * ∑ j ∈ Finset.range J, c r j * v j).sum :=
      List.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (wordOK_sound (h.1.1 r hr) hv)
        (by dsimp [w]; exact_mod_cast r.2.val_nonneg)
    _ = ∑ j ∈ Finset.range J, (rows.map fun r => w r * c r j).sum * v j :=
        (sum_load_mul rows J w c v).symm
    _ ≤ ∑ j ∈ Finset.range J, v j := Finset.sum_le_sum fun j hj => by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hload j (Finset.mem_range.mp hj))
          (hv.1 j (Finset.mem_range.mp hj))

/-- A checked endpoint bounds the onset envelope. -/
theorem endpointOK_sound {p J : ℕ} {s δ B L : NQ} (h : endpointOK p J s δ B L = true) :
    ((J : ℝ) + 1) * s.val - δ.val / 2 - (1 - δ.val) * L.val ≤ (p : ℝ) * B.val := by
  rw [endpointOK, NQ.le_iff, NQ.val_add, NQ.val_nsmul, NQ.val_mul, NQ.val_add,
    NQ.val_add, NQ.val_nsmul, NQ.val_divNat] at h
  have h' : ((J + 1 : ℕ) : ℝ) * s.val + δ.val * L.val ≤
      (p : ℝ) * B.val + δ.val / ((2 : ℕ) : ℝ) + L.val := by exact_mod_cast h
  push_cast at h'
  linarith only [h']

/-- A checked prime table gives a checked dual and both endpoints at every rank below the
three-slot cap. -/
theorem primeOK_sound {p : ℕ} {s C B : NQ} {duals : List RankDual}
    (h : primeOK p s C B duals = true) {J : ℕ} (hJ : 3 * J + 2 ≤ p) :
    dualOK p J (duals.getD J (NQ.ofNat 0, [])).1 (duals.getD J (NQ.ofNat 0, [])).2 = true ∧
      endpointOK p J s (NQ.ofNat 0) B (duals.getD J (NQ.ofNat 0, [])).1 = true ∧
      endpointOK p J s C B (duals.getD J (NQ.ofNat 0, [])).1 = true := by
  simp only [primeOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  have hlt : J < duals.length := by omega
  have hmem : (J, duals[J]) ∈ (List.range duals.length).zip duals := by
    rw [List.mem_iff_getElem]
    exact ⟨J, by simpa using hlt, by simp⟩
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    Bool.and_eq_true, and_assoc] using h.2 _ hmem

end Erdos361.Certificates.Row0PrimeConductors
