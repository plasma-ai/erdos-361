module

public import Erdos361.UpperBound.Rows.Row25.LowerWedge

/-! # Exact cutoff and ratio coverage for the lower-wedge cells -/

@[expose] public section

namespace Erdos361.Row25

open Erdos361.Certificates.Row3Gap

/-- Check a chain of ratio intervals spanning one cutoff slab. References are
indices in the list of cell records. -/
def lowerWedgeRatioCover (cells : List (LowerWedgeCell × List Row)) (sl sh : ℚ) :
    ℚ → ℚ → List ℕ → Bool
  | _, _, [] => false
  | lo, hi, i :: ids =>
      match cells[i]? with
      | none => false
      | some (L, _) => decide (L.slo ≤ sl ∧ sh ≤ L.shi ∧ L.zlo ≤ lo ∧ lo ≤ L.zhi) &&
          if ids.isEmpty then decide (hi ≤ L.zhi)
          else lowerWedgeRatioCover cells sl sh L.zhi hi ids

/-- On each cutoff slab, use its chain of ratio intervals. -/
def lowerWedgeSlabCover (cells : List (LowerWedgeCell × List Row)) (zl zh : ℚ) :
    ℚ → ℚ → List (ℚ × List ℕ) → Bool
  | _, _, [] => false
  | lo, hi, (sh, ids) :: slabs =>
      (decide (lo ≤ sh) && lowerWedgeRatioCover cells lo sh zl zh ids) &&
        if slabs.isEmpty then decide (hi ≤ sh) else lowerWedgeSlabCover cells zl zh sh hi slabs

private theorem lowerWedgeRatioCover_mem {cells : List (LowerWedgeCell × List Row)}
    {sl sh lo hi : ℚ} {ids : List ℕ} {s z : ℝ}
    (h : lowerWedgeRatioCover cells sl sh lo hi ids = true)
    (hs₀ : (sl : ℝ) ≤ s) (hs₁ : s ≤ (sh : ℝ)) (hz₀ : (lo : ℝ) ≤ z) (hz₁ : z ≤ (hi : ℝ)) :
    ∃ cr ∈ cells, (cr.1.slo : ℝ) ≤ s ∧ s ≤ (cr.1.shi : ℝ) ∧
      (cr.1.zlo : ℝ) ≤ z ∧ z ≤ (cr.1.zhi : ℝ) := by
  induction ids generalizing lo with
  | nil => simp [lowerWedgeRatioCover] at h
  | cons i ids ih =>
      cases hget : cells[i]? with
      | none => simp [lowerWedgeRatioCover, hget] at h
      | some cr =>
          rcases cr with ⟨L, rows⟩
          simp only [lowerWedgeRatioCover, hget, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hl, hr, hz, -⟩, hrest⟩ := h
          rcases le_or_gt z (L.zhi : ℝ) with hlast | hlast
          · exact ⟨(L, rows), List.mem_of_getElem? hget,
              (by exact_mod_cast hl : (L.slo : ℝ) ≤ sl).trans hs₀,
              hs₁.trans (by exact_mod_cast hr),
              (by exact_mod_cast hz : (L.zlo : ℝ) ≤ lo).trans hz₀, hlast⟩
          · cases ids with
            | nil =>
                simp at hrest
                exact (not_lt_of_ge (hz₁.trans (by exact_mod_cast hrest)) hlast).elim
            | cons j js =>
                simp at hrest
                exact ih hrest hlast.le

/-- Find a cell containing a point of the closed cutoff and ratio band. -/
theorem lowerWedgeSlabCover_mem {cells : List (LowerWedgeCell × List Row)}
    {lo hi zl zh : ℚ} {slabs : List (ℚ × List ℕ)} {s z : ℝ}
    (h : lowerWedgeSlabCover cells zl zh lo hi slabs = true)
    (hs₀ : (lo : ℝ) ≤ s) (hs₁ : s ≤ (hi : ℝ)) (hz₀ : (zl : ℝ) ≤ z) (hz₁ : z ≤ (zh : ℝ)) :
    ∃ cr ∈ cells, (cr.1.slo : ℝ) ≤ s ∧ s ≤ (cr.1.shi : ℝ) ∧
      (cr.1.zlo : ℝ) ≤ z ∧ z ≤ (cr.1.zhi : ℝ) := by
  induction slabs generalizing lo with
  | nil => simp [lowerWedgeSlabCover] at h
  | cons r slabs ih =>
      rcases r with ⟨sh, ids⟩
      simp only [lowerWedgeSlabCover, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨-, hratio⟩, hrest⟩ := h
      rcases le_or_gt s (sh : ℝ) with hs | hs
      · exact lowerWedgeRatioCover_mem hratio hs₀ hs hz₀ hz₁
      · cases slabs with
        | nil =>
            simp at hrest
            exact (not_lt_of_ge (hs₁.trans (by exact_mod_cast hrest)) hs).elim
        | cons q qs =>
            simp at hrest
            exact ih hrest hs.le

end Erdos361.Row25
