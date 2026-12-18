module

public import Erdos361.Certificates.Row25High.Cover
public import Erdos361.Certificates.Row25High.Sound
import all Erdos361.Certificates.Row25High.Cover
import Erdos361.Certificates.Row25High.Rows
import Erdos361.Certificates.Row25Upper.Middle

/-! # Strict dual costs in the middle and high ranges of the order-thirteen bound -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Row25High

/-- For the growing branch of the word [3, 3], the actual scale gives a strict cap. -/
def fourthHighBranchStrict (c : Cell) : Branch → Bool
  | .direct rows => decide (rows.cost < c.goal)
  | .pair word bounded growing => decide (bounded.cost < c.goal) &&
      (decide (growing.cost < c.goal) || decide (c.size = 2 ∧ word = [3, 3]))

/-- The strict comparison for every leaf of the cell. -/
def fourthHighStrict (c : Cell) : Bool :=
  match c.proof with
  | .empty => true
  | .branch B => fourthHighBranchStrict c B
  | .donor _ narrow cases => fourthHighBranchStrict c narrow &&
      cases.all fun r => fourthHighBranchStrict c r.2.2

private def strictHighSlabs (rs : List Slab) : Bool :=
  rs.all fun r => r.cells.all fun c => fourthHighStrict c.cell

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem middle_strict : strictHighSlabs middleSlabs = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem three_strict : strictHighSlabs threeSlabs = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem two_strict : strictHighSlabs twoSlabs = true := by decide +kernel

theorem fourth_high_dual_lt {rows : Dual} {size : ℕ} {goal : ℚ} (h : dualOK rows size goal = true)
    (hcost : rows.cost < goal) (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hrows : ∀ r ∈ rows,
      ∑ i ∈ Finset.range size, (r.coefficient i : ℝ) * m i ≤ (r.cap : ℝ)) :
    ∑ i ∈ Finset.range size, m i < (goal : ℝ) := by
  have hc : dualOK rows size rows.cost = true := by
    simp only [dualOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, le_rfl⟩
  exact lt_of_le_of_lt (dual_le hc m hm hrows) (Rat.cast_lt.mpr hcost)

private theorem strict_high_mem {rs : List Slab} {left right zl zh : ℚ} {s z : ℝ}
    (h : slabCoverOK left right zl zh rs = true) (hc : strictHighSlabs rs = true)
    (hs₀ : (left : ℝ) ≤ s) (hs₁ : s ≤ (right : ℝ)) (hz₀ : (zl : ℝ) ≤ z) (hz₁ : z ≤ (zh : ℝ)) :
    ∃ r : CertifiedCell, fourthHighStrict r.cell = true ∧ (r.cell.sLo : ℝ) ≤ s ∧
      s ≤ (r.cell.sHi : ℝ) ∧ (r.cell.zLo : ℝ) ≤ z ∧ z ≤ (r.cell.zHi : ℝ) := by
  induction rs generalizing left with
  | nil => simp [slabCoverOK] at h
  | cons r rs ih =>
      simp only [slabCoverOK, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [strictHighSlabs, List.all_cons, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hlo, -⟩, hratio⟩, hrest⟩ := h
      by_cases hhi : s ≤ (r.hi : ℝ)
      · obtain ⟨v, hv, hp⟩ := ratioCover_mem hratio
          ((by exact_mod_cast hlo : (r.lo : ℝ) ≤ left).trans hs₀) hhi hz₀ hz₁
        exact ⟨v, List.all_eq_true.mp hc.1 v hv, hp⟩
      cases rs with
      | nil =>
          simp at hrest
          exact False.elim (hhi (hs₁.trans (by exact_mod_cast hrest)))
      | cons q qs =>
          simp at hrest
          exact ih hrest hc.2 (lt_of_not_ge hhi).le

/-- A checked cell with all costs strict covers each point in either band. -/
theorem fourth_high_cover {s z : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hz : (367 / 1600 ≤ z ∧ z ≤ 497 / 2000) ∨ (1 / 4 ≤ z ∧ z ≤ 11 / 25)) :
    ∃ r : CertifiedCell, fourthHighStrict r.cell = true ∧ (r.cell.sLo : ℝ) ≤ s ∧
      s ≤ (r.cell.sHi : ℝ) ∧ (r.cell.zLo : ℝ) ≤ z ∧ z ≤ (r.cell.zHi : ℝ) := by
  have hsl : ((41 / 180 : ℚ) : ℝ) ≤ s := by simpa using hs
  have hsh : s ≤ ((47 / 200 : ℚ) : ℝ) := by simpa using hs'
  rcases hz with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact strict_high_mem middleSlabs_cover middle_strict hsl hsh (by simpa using hl) (by simpa using hu)
  rcases le_total z (1 / 3) with hz | hz
  · exact strict_high_mem threeSlabs_cover three_strict hsl hsh (by simpa using hl) (by simpa using hz)
  · exact strict_high_mem twoSlabs_cover two_strict hsl hsh (by simpa using hz) (by simpa using hu)

end Erdos361.Reciprocal
