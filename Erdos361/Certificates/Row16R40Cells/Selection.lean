module

public import Erdos361.Certificates.Row16R40Cells.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Selection of a cutoff block and its positive minimum cell -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

/-- The selected cutoff block and a positive cell containing the actual minimum scale. -/
structure Selection (s a : ℝ) where
  /-- Left cutoff of the block. -/
  lower : NQ
  /-- Right cutoff of the block. -/
  upper : NQ
  /-- The corresponding positive minimum cell. -/
  cell : Cell
  /-- The actual cutoff is at or above the left endpoint. -/
  cutoffLower : (lower.val : ℝ) ≤ s
  /-- The actual cutoff is at or below the right endpoint. -/
  cutoffUpper : s ≤ (upper.val : ℝ)
  /-- The block upper endpoint stays in the R40 band. -/
  upperBound : (upper.val : ℝ) ≤ 8 / 29
  /-- The minimum is at or above the cell's left endpoint. -/
  cellLower : (cell.lo.val : ℝ) ≤ a
  /-- The minimum is at or below the cell's right endpoint. -/
  cellUpper : a ≤ (cell.hi.val : ℝ)
  /-- The actual minimum satisfies the matching and donor requirements. -/
  bounds : PositiveBounds lower.val upper.val a cell

/-- A selection can retain any property verified for every cell in its block. -/
theorem select_of_checked_with {L U : NQ} {cells : List Cell} {s a : ℝ}
    {Extra : Selection s a → Prop}
    (hcheck : cells.all (Cell.check L U) = true)
    (hchain : checkChain (NQ.ofFrac 1 1000) (U.divNat 2) cells = true) (hne : cells ≠ [])
    (hL : (1 / 4 : ℝ) ≤ L.val) (hU : (U.val : ℝ) ≤ 8 / 29)
    (hlo : (L.val : ℝ) ≤ s) (hhi : s ≤ U.val) (ha : 1 / 1000 ≤ a) (has : a ≤ s / 2)
    (hx : ∀ c ∈ cells, ∀ hl hc hb, Extra ⟨L, U, c, hlo, hhi, hU, hl, hc, hb⟩) :
    ∃ sel, Extra sel := by
  have ha' : ((NQ.ofFrac 1 1000).val : ℝ) ≤ a := by
    norm_num [NQ.ofFrac, NQ.val, NQ.den]
    exact ha
  have hu' : a ≤ ((U.divNat 2).val : ℝ) := by
    rw [NQ.val_divNat, Rat.cast_div]
    norm_num
    linarith
  obtain ⟨c, hmem, hclo, hchi⟩ := checkChain_sound hchain ha' hu' hne
  have hb := positive_sound hL (List.all_eq_true.mp hcheck _ hmem) hclo hchi
  exact ⟨⟨L, U, c, hlo, hhi, hU, hclo, hchi, hb⟩, hx c hmem hclo hchi hb⟩

/-- The checked data for one block give a selection whenever it contains the cutoff. -/
theorem select_of_checked {L U : NQ} {cells : List Cell} {s a : ℝ}
    (hcheck : cells.all (Cell.check L U) = true)
    (hchain : checkChain (NQ.ofFrac 1 1000) (U.divNat 2) cells = true) (hne : cells ≠ [])
    (hL : (1 / 4 : ℝ) ≤ L.val) (hU : (U.val : ℝ) ≤ 8 / 29)
    (hlo : (L.val : ℝ) ≤ s) (hhi : s ≤ U.val) (ha : 1 / 1000 ≤ a) (has : a ≤ s / 2) :
    Nonempty (Selection s a) := by
  obtain ⟨sel, _⟩ := select_of_checked_with (Extra := fun _ => True) hcheck hchain hne hL hU hlo hhi ha has
    (fun _ _ _ _ _ => trivial)
  exact ⟨sel⟩

end Erdos361.Certificates.Row16R40Cells
