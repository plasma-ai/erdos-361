module

public import Erdos361.Certificates.Row24UpperPacking.Cells
public import Erdos361.Certificates.Row24UpperPacking.GeometrySound
public import Erdos361.Certificates.Row24UpperPacking.CornerCover
public import Erdos361.Certificates.Row24Signed.Cover
public import Erdos361.UpperBound.Rows.Row24.X7Cover
import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Joining the upper packing trapezoids to the lower packing reduction -/

@[expose] public section

open Filter

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form cutoff least)

def Cell.toSigned (c : Cell) : Row24Signed.Cell :=
  let lower := (c.lo₁ - c.lo₀) / (c.s₁ - c.s₀)
  let upper := (c.hi₁ - c.hi₀) / (c.s₁ - c.s₀)
  ⟨c.s₀, c.s₁, c.lo₀ - lower * c.s₀, lower, c.hi₀ - upper * c.s₀, upper, 0⟩

private theorem Cell.contains_of_signed {c : Cell} {a s : ℝ} (h : c.toSigned.Mem a s) :
    c.Contains a s := by
  obtain ⟨h₀, h₁, hlo, hhi⟩ := h
  intro row hr
  simp only [Cell.trapezoidRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simpa [packingPoint, sub_nonneg, Cell.toSigned] using h₀
  · simpa [packingPoint, sub_nonneg, Cell.toSigned] using h₁
  · simpa [packingPoint, sub_nonneg, Cell.toSigned, Row24Signed.Cell.lower, Row24Signed.Line.val,
      add_comm] using hlo
  · simpa [packingPoint, sub_nonneg, Cell.toSigned, Row24Signed.Cell.upper, Row24Signed.Line.val,
      add_comm] using hhi

def Cell.cornerGeometryRows (c : Cell) : List Form :=
  [cutoff.sub (.const (737 / 1680)), (Form.const (221 / 500)).sub cutoff,
    least.sub (.const (247 / 2310)), (Form.const (27 / 250)).sub least, beta.sub least, c.trimSign]

def Cell.checkCornerGeometry (c : Cell) : Bool :=
  c.cornerGeometryRows.all c.cornersOK

structure CheckedUpperCell where
  cell : Cell
  ready : if cell.corner then cell.checkCornerCaps = true ∧ cell.checkCornerGeometry = true
    else cell.checkGeometry = true ∧ ∃ ws : List Proof, cell.checkReduced ws = true

private theorem CheckedUpperCell.profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : Erdos361.StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (c : CheckedUpperCell) (hbox : c.cell.Contains a s) : P s ≤ (5 * s - 1) / 11 := by
  cases hc : c.cell.corner
  · have h : c.cell.checkGeometry = true ∧ ∃ ws, c.cell.checkReduced ws = true := by
      simpa [hc] using c.ready
    obtain ⟨hgeom, ws, hcert⟩ := h
    exact profile_le_upperPacking_cell hP hclass hgeom hcert hbox
  · have h : c.cell.checkCornerCaps = true ∧ c.cell.checkCornerGeometry = true := by
      simpa [hc] using c.ready
    obtain ⟨hcert, hgeom⟩ := h
    have hshape := hcert
    simp only [Cell.checkCornerCaps, Bool.and_eq_true] at hshape
    have hs := hshape.1.1.1
    simp only [Cell.shapeOK, decide_eq_true_eq] at hs
    have hrow (f : Form) (hf : f ∈ c.cell.cornerGeometryRows) : 0 ≤ f.val (packingPoint a s 0) :=
      corners_sound hbox hs.2.1 (List.all_eq_true.mp hgeom f hf)
    have h₀ := hrow (cutoff.sub (.const (737 / 1680))) (by simp [Cell.cornerGeometryRows])
    have h₁ := hrow ((Form.const (221 / 500)).sub cutoff) (by simp [Cell.cornerGeometryRows])
    have h₂ := hrow (least.sub (.const (247 / 2310))) (by simp [Cell.cornerGeometryRows])
    have h₃ := hrow ((Form.const (27 / 250)).sub least) (by simp [Cell.cornerGeometryRows])
    have h₄ := hrow (beta.sub least) (by simp [Cell.cornerGeometryRows])
    have h₅ := hrow c.cell.trimSign (by simp [Cell.cornerGeometryRows])
    norm_num [packingPoint] at h₀ h₁ h₂ h₃
    rw [Row24Signed.Form.val_sub, Row24Signed.val_least] at h₄
    norm_num [beta, Form.val, packingPoint] at h₄
    refine Row24.profile_le_upperPacking_cornerCell hP hclass (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hcert hbox ?_
    cases ht : c.cell.zeroTrim <;>
      norm_num [Cell.trimSign, ht, trimRaw, packingPoint] at h₅ ⊢ <;> linarith

/-- A vertical chain runs from the upper edge of the lower packing region to the smaller of
the two global caps. -/
def upperSlab (c : Row24Signed.Cell) (mode : Bool × List ℕ) : Row24Signed.Slab :=
  let top : Row24Signed.Line := if mode.1 then (-7 / 33, 24 / 33) else (27 / 250, 0)
  ⟨⟨c.sLo, c.sHi, c.aHiConst, c.aHiSlope, top.1, top.2, 0⟩, mode.2⟩

/-- The same cutoff strip as the lower packing witness supplies the matching upper chain. -/
theorem profile_le_aboveX7_of_checked {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : Erdos361.StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    {checked : List CheckedUpperCell} (hcells : checked.map CheckedUpperCell.cell = cells)
    {joins : List (Row24Signed.Cell × (Bool × List ℕ))}
    (hjoins : joins.map Prod.fst = Row24Signed.x7ReduceCells)
    (hok : joins.all (fun (c, mode) => (upperSlab c mode).okFor (cells.map Cell.toSigned)) = true)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (hAbove : Row24.AboveX7 a s) : P s ≤ (5 * s - 1) / 11 := by
  obtain ⟨x, hx, hx₀, hx₁, hxa⟩ := hAbove
  have hx' : x ∈ joins.map Prod.fst := hjoins.symm ▸ hx
  obtain ⟨⟨y, mode⟩, hmode, hy⟩ := List.mem_map.mp hx'
  change y = x at hy
  subst y
  have hmem : (upperSlab x mode).region.Mem a s := by
    refine ⟨hx₀, hx₁, hxa.le, ?_⟩
    cases hb : mode.1
    · simpa [upperSlab, hb, Row24Signed.Cell.upper, Row24Signed.Line.val] using haMax
    · norm_num [upperSlab, hb, Row24Signed.Cell.upper, Row24Signed.Line.val]
      linarith
  obtain ⟨c, hc, hcmem⟩ := Row24Signed.Slab.coverCells (List.all_eq_true.mp hok _ hmode) hmem
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp hc
  have hcell' : cell ∈ checked.map CheckedUpperCell.cell := hcells.symm ▸ hcell
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hcell'
  exact entry.profile_le hP hclass (Cell.contains_of_signed hcmem)

end Erdos361.Certificates.Row24UpperPacking
