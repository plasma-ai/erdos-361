module

public import Erdos361.Certificates.Row24Signed.Unit.Index
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! # Trapezoid coverage for the signed donor certificates

A vertical slice of a region is covered by a chain of trapezoids. Each trapezoid contains
the slice's cutoff interval, and consecutive affine boundary lines agree.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

abbrev Line := ℚ × ℚ

def Cell.lower (c : Cell) : Line := (c.aLoConst, c.aLoSlope)

def Cell.upper (c : Cell) : Line := (c.aHiConst, c.aHiSlope)

def chainOK (cells : List Cell) (sLo sHi : ℚ) (upper : Line) : Line → List ℕ → Bool
  | lower, [] => decide (lower = upper)
  | lower, i :: rest =>
    match cells[i]? with
    | none => false
    | some cell =>
      decide (cell.sLo ≤ sLo ∧ sHi ≤ cell.sHi ∧ cell.lower = lower) &&
      chainOK cells sLo sHi upper cell.upper rest

structure Slab where
  region : Cell
  chain : List ℕ

def Slab.okFor (cells : List Cell) (slab : Slab) : Bool :=
  !slab.chain.isEmpty &&
    chainOK cells slab.region.sLo slab.region.sHi slab.region.upper slab.region.lower slab.chain

def Slab.ok (slab : Slab) : Bool := slab.okFor (unitArchive.map CheckedStrip.cell)

noncomputable def Line.val (l : Line) (s : ℝ) : ℝ := l.1 + l.2 * s

def Cell.Mem (c : Cell) (a s : ℝ) : Prop :=
  (c.sLo : ℝ) ≤ s ∧ s ≤ (c.sHi : ℝ) ∧ c.lower.val s ≤ a ∧ a ≤ c.upper.val s

private theorem chain_cover {cells : List Cell} {sLo sHi : ℚ} {lo hi : Line} {indices : List ℕ}
    (hok : chainOK cells sLo sHi hi lo indices = true) (hne : indices ≠ [])
    {a s : ℝ} (hsLo : (sLo : ℝ) ≤ s) (hsHi : s ≤ (sHi : ℝ))
    (haLo : lo.val s ≤ a) (haHi : a ≤ hi.val s) :
    ∃ c ∈ cells, c.Mem a s := by
  induction indices generalizing lo with
  | nil => exact (hne rfl).elim
  | cons i rest ih =>
    simp only [chainOK] at hok
    cases hget : cells[i]? with
    | none => simp [hget] at hok
    | some cell =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hL, hH, heq⟩, htail⟩ := hok
      by_cases h : a ≤ cell.upper.val s
      · refine ⟨cell, List.mem_of_getElem? hget, ?_⟩
        exact ⟨(Rat.cast_le.mpr hL).trans hsLo, hsHi.trans (Rat.cast_le.mpr hH),
          heq.symm ▸ haLo, h⟩
      · have hne' : rest ≠ [] := by
          intro hnil
          have htop : cell.upper = hi := by simpa [hnil, chainOK] using htail
          exact h (htop.symm ▸ haHi)
        exact ih htail hne' (le_of_not_ge h)

/-- Every point of a checked slab lies in one of the physical certificate cells. -/
theorem Slab.coverCells {cells : List Cell} {slab : Slab} (h : slab.okFor cells = true)
    {a s : ℝ} (hm : slab.region.Mem a s) : ∃ c ∈ cells, c.Mem a s := by
  simp only [Slab.okFor, Bool.and_eq_true] at h
  have hne : slab.chain ≠ [] := by
    intro he
    simpa [he] using h.1
  exact chain_cover h.2 hne hm.1 hm.2.1 hm.2.2.1 hm.2.2.2

theorem Slab.cover {slab : Slab} (h : slab.ok = true) {a s : ℝ} (hm : slab.region.Mem a s) :
    ∃ c ∈ unitArchive, c.cell.Mem a s := by
  obtain ⟨c, hc, hmem⟩ := Slab.coverCells (cells := unitArchive.map CheckedStrip.cell) h hm
  obtain ⟨strip, hstrip, rfl⟩ := List.mem_map.mp hc
  exact ⟨strip, hstrip, hmem⟩

end Erdos361.Certificates.Row24Signed
