module

public import Erdos361.Certificates.Row25High.Physical

/-! # The closed cover of the High ratio bands -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- A cell with its arithmetic and physical certificates. -/
structure CertifiedCell where
  cell : Cell
  checked : cell.checked = true

/-- A cutoff slab and the ratio cells spanning it. -/
structure Slab where
  lo : ℚ
  hi : ℚ
  cells : List CertifiedCell

/-- Check the chain of ratio cells through one cutoff slab. -/
def ratioCoverOK (left right sl sh : ℚ) : List CertifiedCell → Bool
  | [] => false
  | r :: rs =>
      decide (r.cell.sLo ≤ sl ∧ sh ≤ r.cell.sHi ∧ r.cell.zLo ≤ left) &&
      if rs.isEmpty then decide (right ≤ r.cell.zHi)
      else ratioCoverOK r.cell.zHi right sl sh rs

/-- Check the chain of cutoff slabs through a ratio band. -/
def slabCoverOK (left right zl zh : ℚ) : List Slab → Bool
  | [] => false
  | r :: rs =>
      decide (r.lo ≤ left ∧ r.lo ≤ r.hi) && ratioCoverOK zl zh r.lo r.hi r.cells &&
      if rs.isEmpty then decide (right ≤ r.hi) else slabCoverOK r.hi right zl zh rs

private theorem ratioCover_mem {rs : List CertifiedCell} {left right sl sh : ℚ} {s z : ℝ}
    (h : ratioCoverOK left right sl sh rs = true)
    (hs₀ : (sl : ℝ) ≤ s) (hs₁ : s ≤ (sh : ℝ)) (hz₀ : (left : ℝ) ≤ z) (hz₁ : z ≤ (right : ℝ)) :
    ∃ r ∈ rs, (r.cell.sLo : ℝ) ≤ s ∧ s ≤ (r.cell.sHi : ℝ) ∧ (r.cell.zLo : ℝ) ≤ z ∧ z ≤ (r.cell.zHi : ℝ) := by
  induction rs generalizing left with
  | nil => simp [ratioCoverOK] at h
  | cons r rs ih =>
      simp only [ratioCoverOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hsl, hsh, hzl⟩, hrest⟩ := h
      by_cases hzh : z ≤ (r.cell.zHi : ℝ)
      · refine ⟨r, List.mem_cons_self, (by exact_mod_cast hsl : (r.cell.sLo : ℝ) ≤ sl).trans hs₀,
          hs₁.trans (by exact_mod_cast hsh), (by exact_mod_cast hzl : (r.cell.zLo : ℝ) ≤ left).trans hz₀, hzh⟩
      cases rs with
      | nil =>
          simp at hrest
          exact False.elim (hzh (hz₁.trans (by exact_mod_cast hrest)))
      | cons q qs =>
          simp at hrest
          obtain ⟨v, hv, hc⟩ := ih hrest (lt_of_not_ge hzh).le
          exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩

/-- The checked chains cover the cutoff and ratio coordinates of every point of the band. -/
theorem slabCover_mem {rs : List Slab} {left right zl zh : ℚ} {s z : ℝ}
    (h : slabCoverOK left right zl zh rs = true)
    (hs₀ : (left : ℝ) ≤ s) (hs₁ : s ≤ (right : ℝ)) (hz₀ : (zl : ℝ) ≤ z) (hz₁ : z ≤ (zh : ℝ)) :
    ∃ r : CertifiedCell, (r.cell.sLo : ℝ) ≤ s ∧ s ≤ (r.cell.sHi : ℝ) ∧
      (r.cell.zLo : ℝ) ≤ z ∧ z ≤ (r.cell.zHi : ℝ) := by
  induction rs generalizing left with
  | nil => simp [slabCoverOK] at h
  | cons r rs ih =>
      simp only [slabCoverOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlo, -⟩, hratio⟩, hrest⟩ := h
      by_cases hhi : s ≤ (r.hi : ℝ)
      · obtain ⟨v, -, hv⟩ := ratioCover_mem hratio
          ((by exact_mod_cast hlo : (r.lo : ℝ) ≤ left).trans hs₀) hhi hz₀ hz₁
        exact ⟨v, hv⟩
      cases rs with
      | nil =>
          simp at hrest
          exact False.elim (hhi (hs₁.trans (by exact_mod_cast hrest)))
      | cons q qs =>
          simp at hrest
          exact ih hrest (lt_of_not_ge hhi).le

end Erdos361.Certificates.Row25High
