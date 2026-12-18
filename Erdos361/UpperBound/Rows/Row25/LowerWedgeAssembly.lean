module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlabSound
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab0Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab1Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab2Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The six cutoff slabs of the Row 25 lower wedge -/

@[expose] public section

namespace Erdos361.Row25

open Certificates.Row3Gap

/-- The two selected-row checks complete a single slab's prefix comparison. -/
private theorem scaled_lowerWedge_of_checked_slab {cells : List (LowerWedgeCell × List Row)}
    {lo hi : ℚ} {chains : List (ℚ × List ℕ)} {s : ℝ}
    {words : List ((ℕ × ℕ) × LowerWedgeW32Recipe)} {aux : List ((ℕ × ℕ) × LowerWedgeSelection)}
    (hcover : lowerWedgeSlabCover cells (5 / 47) (1593 / 8000) lo hi chains = true)
    (hchecked : cells.all (fun cr => lowerWedgeGeometryOK cr.1 && lowerWedgeDualOK cr.1 cr.2) = true)
    (hsource : lowerWedgeSourcesOK cells words aux = true)
    (haux : aux.all (lowerWedgeSelectionAt cells) = true)
    (hwords : words.all (lowerWedgeW32At cells) = true)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (hlo : (lo : ℝ) ≤ s) (hhi : s ≤ (hi : ℝ)) :
    ScaledPrefixBound 4620 s (bound s) (1 / 40) (1593 / 8000 * s) := by
  refine scaled_lowerWedge_of_sources hcover hchecked hsource haux hs hs' hlo hhi ?_
  intro U S P a hP hdiv ha ha' hex i j L rows r W hcell hrow hW hsl hsh hz₀ hz₁
  obtain ⟨hgeom, hcoeff, horders⟩ := lowerWedgeW32At_checked hwords hW hcell hrow
  exact lowerWedge_W32_sound hgeom hcoeff horders hP hdiv hs hs' ha ha' hex hsl hsh hz₀ hz₁

/-- On the full cutoff interval, the six closed slabs cover the lower wedge. -/
theorem scaled_lowerWedge {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (1 / 40) (1593 / 8000 * s) := by
  rcases le_total s ((2473 / 10800 : ℚ) : ℝ) with h₀ | h₀
  · exact scaled_lowerWedge_of_checked_slab lowerWedgeSlab0_coverOK lowerWedgeSlab0_checked
      lowerWedgeSlab0Sources_checked lowerWedgeSlab0Aux_checked lowerWedgeSlab0W32_checked
      hs hs' (by
        norm_num
        linarith only [hs]) h₀
  rcases le_total s ((1243 / 5400 : ℚ) : ℝ) with h₁ | h₁
  · exact scaled_lowerWedge_of_checked_slab lowerWedgeSlab1_coverOK lowerWedgeSlab1_checked
      lowerWedgeSlab1Sources_checked lowerWedgeSlab1Aux_checked lowerWedgeSlab1W32_checked
      hs hs' h₀ h₁
  rcases le_total s ((833 / 3600 : ℚ) : ℝ) with h₂ | h₂
  · exact scaled_lowerWedge_of_checked_slab lowerWedgeSlab2_coverOK lowerWedgeSlab2_checked
      lowerWedgeSlab2Sources_checked lowerWedgeSlab2Aux_checked lowerWedgeSlab2W32_checked
      hs hs' h₁ h₂
  rcases le_total s ((157 / 675 : ℚ) : ℝ) with h₃ | h₃
  · exact scaled_lowerWedge_of_checked_slab lowerWedgeSlab3_coverOK lowerWedgeSlab3_checked
      lowerWedgeSlab3Sources_checked lowerWedgeSlab3Aux_checked lowerWedgeSlab3W32_checked
      hs hs' h₂ h₃
  rcases le_total s ((101 / 432 : ℚ) : ℝ) with h₄ | h₄
  · exact scaled_lowerWedge_of_checked_slab lowerWedgeSlab4_coverOK lowerWedgeSlab4_checked
      lowerWedgeSlab4Sources_checked lowerWedgeSlab4Aux_checked lowerWedgeSlab4W32_checked
      hs hs' h₃ h₄
  · exact scaled_lowerWedge_of_checked_slab lowerWedgeSlab5_coverOK lowerWedgeSlab5_checked
      lowerWedgeSlab5Sources_checked lowerWedgeSlab5Aux_checked lowerWedgeSlab5W32_checked
      hs hs' h₄ (by
        norm_num
        linarith only [hs'])

end Erdos361.Row25
