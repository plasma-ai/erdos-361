module

public import Erdos361.Certificates.Row25Upper.Cover
import all Erdos361.Certificates.Row25Upper.Cover
import Erdos361.Certificates.Row25Upper.Five
import Erdos361.Certificates.Row25Upper.Four
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict costs for the four- and five-window direct comparisons -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Row25High Certificates.Row25Upper

private def strictDirectCost (d : DirectCell) : Bool :=
  decide (middleCost d.cell d.middle + outerCost d.cell d.short.cap d.outer +
    tailCost d.cell < d.cell.goal)

private def strictDirectSlabs (rs : List DirectSlab) : Bool :=
  rs.all fun r => r.cells.all fun c => strictDirectCost c.direct

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem five_strict : strictDirectSlabs fiveSlabs = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem four_strict : strictDirectSlabs fourSlabs = true := by decide +kernel

private theorem strict_direct_mem {rs : List DirectSlab} {left right zl zh : ℚ} {s z : ℝ}
    (h : directSlabCoverOK left right zl zh rs = true) (hc : strictDirectSlabs rs = true)
    (hs₀ : (left : ℝ) ≤ s) (hs₁ : s ≤ (right : ℝ)) (hz₀ : (zl : ℝ) ≤ z) (hz₁ : z ≤ (zh : ℝ)) :
    ∃ r : CertifiedDirect, strictDirectCost r.direct = true ∧
      (r.cell.sLo : ℝ) ≤ s ∧ s ≤ (r.cell.sHi : ℝ) ∧
      (r.cell.zLo : ℝ) ≤ z ∧ z ≤ (r.cell.zHi : ℝ) := by
  induction rs generalizing left with
  | nil => simp [directSlabCoverOK] at h
  | cons r rs ih =>
    simp only [directSlabCoverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [strictDirectSlabs, List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hlo, -⟩, hratio⟩, hrest⟩ := h
    by_cases hhi : s ≤ (r.hi : ℝ)
    · obtain ⟨v, hv, hcell⟩ := directRatioCover_mem hratio
        ((by exact_mod_cast hlo : (r.lo : ℝ) ≤ left).trans hs₀) hhi hz₀ hz₁
      exact ⟨v, List.all_eq_true.mp hc.1 _ hv, hcell⟩
    cases rs with
    | nil =>
      simp at hrest
      exact False.elim (hhi (hs₁.trans (by exact_mod_cast hrest)))
    | cons q qs =>
      simp at hrest
      exact ih hrest hc.2 (lt_of_not_ge hhi).le

private theorem strict_direct_cell {s a : ℝ} {zl zh : ℚ} {rs : List DirectSlab}
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : (zl : ℝ) * s ≤ a) (ha' : a ≤ (zh : ℝ) * s) (hzh : (zh : ℝ) ≤ 1 / 4)
    (hc : directSlabCoverOK (41 / 180) (47 / 200) zl zh rs = true)
    (hstrict : strictDirectSlabs rs = true) :
    ∃ r : CertifiedDirect, r.direct.cell.Contains s a ∧
      middleCost r.direct.cell r.direct.middle +
        outerCost r.direct.cell r.direct.short.cap r.direct.outer +
        tailCost r.direct.cell < r.direct.cell.goal := by
  have hs₀ : 0 < s := by linarith
  let z := a / s
  have hzl : (zl : ℝ) ≤ z := (le_div_iff₀ hs₀).mpr ha
  have hzh' : z ≤ (zh : ℝ) := (div_le_iff₀ hs₀).mpr ha'
  have hsl : ((41 / 180 : ℚ) : ℝ) ≤ s := by simpa using hs
  have hsh : s ≤ ((47 / 200 : ℚ) : ℝ) := by simpa using hs'
  have heq : z * s = a := div_mul_cancel₀ _ hs₀.ne'
  obtain ⟨r, hcost, hlo, hhi, hlow, hhigh⟩ := strict_direct_mem hc hstrict hsl hsh hzl hzh'
  refine ⟨r, ⟨hlo, hhi, ?_, ?_, ?_⟩, of_decide_eq_true hcost⟩
  · rw [← heq]
    exact mul_le_mul_of_nonneg_right hlow hs₀.le
  · rw [← heq]
    exact mul_le_mul_of_nonneg_right hhigh hs₀.le
  · linarith only [ha', hs', mul_le_mul_of_nonneg_right hzh hs₀.le]

/-- The direct cover supplies a checked cell with a strict cost margin. -/
theorem fourth_thirteen_direct_cost {s a : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (ha : 1593 / 8000 * s ≤ a) (ha' : a ≤ 367 / 1600 * s) :
    ∃ r : CertifiedDirect, r.direct.cell.Contains s a ∧
      middleCost r.direct.cell r.direct.middle +
        outerCost r.direct.cell r.direct.short.cap r.direct.outer +
        tailCost r.direct.cell < r.direct.cell.goal := by
  rcases le_total a (1 / 5 * s) with h | h
  · exact strict_direct_cell hs hs' (by simpa using ha) (by simpa using h) (by norm_num)
      fiveSlabs_cover five_strict
  · exact strict_direct_cell hs hs' (by simpa using h) (by simpa using ha') (by norm_num)
      fourSlabs_cover four_strict

end Erdos361.Reciprocal
