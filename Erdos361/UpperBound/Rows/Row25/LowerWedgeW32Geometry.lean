module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Expand
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeNonWord
public import Erdos361.Certificates.Row25High.Pure
import Erdos361.Certificates.Row3Gap.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Check the W32 cutoff, inheritance and width data on a closed cell -/

@[expose] public section

namespace Erdos361.Row25

open Erdos361.Certificates.Row25High

namespace LowerWedgeW32Recipe

def index (W : LowerWedgeW32Recipe) (i : ℕ) : ℕ := ((W.slots[i]?).getD (0, 0)).1

def trimAt (W : LowerWedgeW32Recipe) (i : ℕ) : ℚ :=
  if i + 1 = W.slots.length then W.trimFee / W.copies i else 0

def time (W : LowerWedgeW32Recipe) (i : ℕ) : Affine :=
  ⟨1, -(W.index i : ℚ), -W.trimAt i⟩

def inheritForm (W : LowerWedgeW32Recipe) (i j : ℕ) : Affine :=
  ⟨(W.inherits i j : ℚ) - 1,
    (W.index i : ℚ) - (W.inherits i j : ℚ) * W.index j,
    W.trimAt i - (W.inherits i j : ℚ) * W.trimAt j⟩

def budget (W : LowerWedgeW32Recipe) : Affine :=
  ⟨∑ i ∈ Finset.range W.slots.length, (W.copies i : ℚ),
    -1 - ∑ i ∈ Finset.range W.slots.length, (W.copies i : ℚ) * W.index i,
    -1 - ∑ i ∈ Finset.range W.slots.length, (W.copies i : ℚ) * W.trimAt i⟩

/-- Check that constants dominate the physical time and host bounds. -/
def slotOK (W : LowerWedgeW32Recipe) (c : Cell) (i : ℕ) : Bool :=
  (((decide (0 < W.copies i ∧ W.index i < c.size) &&
    c.affineOK ⟨-1, W.index i, W.trimAt i⟩) &&
    decide (c.maxAt (W.time i) ≤ (W.times[i]?).getD 0)) &&
    decide (0 ≤ (W.hosts[i]?).getD 0 ∧ c.hostBound (W.index i) ≤ (W.hosts[i]?).getD 0)) &&
    (List.range W.slots.length).all fun j =>
      decide (j ≤ i ∨ 1 ≤ W.inherits i j) && c.affineOK (W.inheritForm i j)

/-- A 64-order claim needs four intact top slots in a genuinely strict word.
The minimum-order-eight route also allows the adjusted seam cutoff. -/
def geometryOK (W : LowerWedgeW32Recipe) (L : LowerWedgeCell) : Bool :=
  let c := L.effective
  (decide (0 < L.zlo ∧ 0 < L.zhi ∧ 2 ≤ W.arity ∧ 0 ≤ W.trimFee ∧ c.scaleHi ≤ W.upper) &&
    (List.range W.slots.length).all (W.slotOK c)) &&
    ((decide (W.orderFloor = 8) && c.affineOK W.budget) ||
      (decide (W.orderFloor = 64 ∧ L.seam = false ∧ W.index 0 = 0 ∧ 4 ≤ W.copies 0 ∧
          W.trimAt 0 = 0) && c.strictAffineOK W.budget))

/-- Written as an affine form, the word budget is exactly the sum over its
weighted trimmed cutoffs less the target and the period. -/
theorem budget_val (W : LowerWedgeW32Recipe) (s a : ℝ) :
    W.budget.val s a =
      (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * (W.time i).val s a) - (1 + a) := by
  unfold budget time Affine.val
  push_cast
  simp only [one_mul]
  have hsum :
      (∑ i ∈ Finset.range W.slots.length,
        (W.copies i : ℝ) * (s + -(W.index i : ℝ) * a + -(W.trimAt i : ℝ))) =
      (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ)) * s -
        (∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * W.index i) * a -
        ∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * W.trimAt i := by
    calc
      _ = ∑ i ∈ Finset.range W.slots.length,
          ((W.copies i : ℝ) * s - ((W.copies i : ℝ) * W.index i) * a -
            (W.copies i : ℝ) * W.trimAt i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsum]
  ring

/-- The individual time and host tests hold throughout the effective cell. -/
theorem slot_geometry {W : LowerWedgeW32Recipe} {c : Cell} {s a : ℝ} {i : ℕ}
    (hslot : W.slotOK c i = true) (hc : c.Contains s a)
    (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) :
    0 < W.copies i ∧ W.index i < c.size ∧ 0 ≤ (W.time i).val s a ∧
      (W.time i).val s a ≤ ((W.times[i]?).getD 0 : ℝ) := by
  simp only [slotOK, Bool.and_eq_true, decide_eq_true_eq] at hslot
  obtain ⟨⟨⟨⟨⟨hcopies, hindex⟩, hnonneg⟩, htime⟩, -⟩, -⟩ := hslot
  have h₁ := Cell.affine_le hnonneg hc hz₀ hz₁
  have h₂ := Cell.le_maxAt (f := W.time i) hc hz₀ hz₁
  refine ⟨hcopies, hindex, ?_, h₂.trans ((Rat.cast_le (K := ℝ)).mpr htime)⟩
  unfold time Affine.val at *
  push_cast at h₁ ⊢
  linarith only [h₁]

/-- Attach a W32 recipe to exactly the sparse row used by the dual. -/
def rowOK (W : LowerWedgeW32Recipe) (L : LowerWedgeCell)
    (r : Certificates.Row3Gap.Row) : Bool :=
  (decide (r.terms = W.slots.map (fun (i, k) => (i, (k : ℤ)))) &&
    decide (0 < r.weight)) && W.slots.all (fun slot => decide (slot.1 < L.windows))

/-- The sparse dual coefficients act on precisely the slots of the word. -/
theorem rowValue_eq {W : LowerWedgeW32Recipe} {L : LowerWedgeCell} {r : Certificates.Row3Gap.Row}
    (hr : W.rowOK L r = true) (m : ℕ → ℝ) :
    (∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) * m j) =
      ∑ i ∈ Finset.range W.slots.length, (W.copies i : ℝ) * m (W.index i) := by
  have hcheck := hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hterms, hweight⟩, hslots⟩ := hcheck
  let C : Certificates.Row3Gap.Cell := ⟨0, 0, 0, L.windows⟩
  have hrow : Certificates.Row3Gap.rowOK C r = true := by
    simp only [Certificates.Row3Gap.rowOK, Bool.and_eq_true, decide_eq_true_eq, hterms,
      List.all_map, Function.comp_def]
    exact ⟨hweight, hslots⟩
  have h := Certificates.Row3Gap.rowValue_eq_terms hrow m
  change (∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) * m j) =
    (r.terms.map fun t => (t.2 : ℝ) * m t.1).sum at h
  rw [h, hterms, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [copies, index, Function.comp_def, List.getElem?_eq_getElem i.isLt, Option.getD_some,
    Int.cast_natCast]

/-- The checked cutoff inheritance is an inequality over the actual trimmed
cutoffs, including on the closed edges of the cell. -/
theorem inherit_le {W : LowerWedgeW32Recipe} {c : Cell} {s a : ℝ} {i j : ℕ}
    (hslot : W.slotOK c i = true) (hj : j < W.slots.length)
    (hc : c.Contains s a) (hlo : (0 : ℝ) < c.zLo) (hhi : (0 : ℝ) < c.zHi) :
    (W.inherits i j : ℝ) * (W.time j).val s a ≤ (W.time i).val s a := by
  simp only [slotOK, Bool.and_eq_true] at hslot
  have hcheck := List.all_eq_true.mp hslot.2 j (List.mem_range.mpr hj)
  have h := Cell.affine_le (Bool.and_eq_true_iff.mp hcheck).2 hc hlo hhi
  unfold inheritForm Affine.val at h
  unfold time Affine.val
  push_cast at h ⊢
  nlinarith only [h]

/-- Inheritance from a later slot supplies the required nesting. -/
theorem nested_le {W : LowerWedgeW32Recipe} {c : Cell} {s a : ℝ} {i j : ℕ}
    (hi : W.slotOK c i = true) (hj : W.slotOK c j = true) (hj' : j < W.slots.length)
    (hij : i < j) (hc : c.Contains s a) (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi) :
    (W.time j).val s a ≤ (W.time i).val s a := by
  have hfit := W.inherit_le hi hj' hc hz₀ hz₁
  have hpos := (W.slot_geometry hj hc hz₀ hz₁).2.2.1
  simp only [slotOK, Bool.and_eq_true] at hi
  have hd := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hi.2 j (List.mem_range.mpr hj'))).1
  have hmul : (1 : ℝ) ≤ W.inherits i j := by
    exact_mod_cast hd.resolve_left (not_le_of_gt hij)
  have hle := mul_le_mul_of_nonneg_right hmul hpos
  simpa only [one_mul] using hle.trans hfit

end LowerWedgeW32Recipe
end Erdos361.Row25
