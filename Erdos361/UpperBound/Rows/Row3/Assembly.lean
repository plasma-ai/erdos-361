module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Rows.Row3.TripledCores
import Erdos361.UpperBound.Anchors.A1.Main
import Erdos361.UpperBound.Rows.Row3.Eight
import Erdos361.UpperBound.Rows.Row3.Gap
import Erdos361.UpperBound.Rows.Row3.Late
import Erdos361.UpperBound.Rows.Row3.LowerMesh
import Erdos361.UpperBound.Rows.Row3.Mesh
import Mathlib.Tactic.NormNum

/-! # Combining the scale ranges of middle row 3 -/

@[expose] public section

namespace Erdos361

open Shared

/-- Middle row 3 follows from the order-eight tripled gate, range B and the gap in range C. -/
theorem row3_holds_of_remaining (h8 : Row3.EightGate)
    (hB : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (11 / 500) (1 / 25))
    (hgap : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (2921 / 70400) (4283 / 100000)) :
    (⟨60060, 67 / 220, 67 / 220, 0, 3 / 55⟩ : MiddleRow).Holds := by
  have hbound : ScaledPrefixBound 60060 (67 / 220) (3 / 55) 0 (67 / 220) := by
    apply scaledPrefixBound_of_profiles
    intro U S P a hP hS ha _ hhi hex
    rcases le_total a (11 / 500) with hA | hA
    · exact hex.not_ge ((Row3.small_of_eight h8).profile_le hP hS ha hA)
    rcases le_total a (1 / 25) with hB' | hB'
    · exact hex.not_ge (hB.profile_le hP hS hA hB')
    rcases le_total a (2921 / 70400) with hC | hC
    · exact Row3.mesh_false hP (hS.mono fun _ h => h.1) hex (Or.inl ⟨hB', hC⟩)
    rcases le_total a (4283 / 100000) with hG | hG
    · exact hex.not_ge (hgap.profile_le hP hS hC hG)
    rcases le_total a (1099 / 20000) with hC' | hC'
    · exact Row3.mesh_false hP (hS.mono fun _ h => h.1) hex (Or.inr ⟨hG, hC'⟩)
    rcases le_total a (327 / 5000) with hD | hD
    · exact hex.not_ge (Row3.late.profile_le hP hS hC' hD)
    exact hex.not_ge (((A1.scaledPrefixBound (67 / 220)).restrict
      (by norm_num : 420 ∣ 60060)).profile_le hP hS hD hhi)
  apply (middleRow_point_iff _ _ _).mpr
  simpa using hbound.middleThreshold le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- Range B and the gap in range C suffice for the point bound in row 3. -/
theorem row3_holds_of_scale_gaps
    (hB : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (11 / 500) (1 / 25))
    (hgap : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (2921 / 70400) (4283 / 100000)) :
    (⟨60060, 67 / 220, 67 / 220, 0, 3 / 55⟩ : MiddleRow).Holds :=
  row3_holds_of_remaining Row3.eightGate hB hgap

/-- Only the gap in range C remains after applying the lower mesh. -/
theorem row3_holds_of_middle_gap
    (hgap : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (2921 / 70400) (4283 / 100000)) :
    (⟨60060, 67 / 220, 67 / 220, 0, 3 / 55⟩ : MiddleRow).Holds :=
  row3_holds_of_scale_gaps Row3.lowerMesh hgap

/-- Middle row 3 on multiples of `60060`. -/
theorem row3_holds : (⟨60060, 67 / 220, 67 / 220, 0, 3 / 55⟩ : MiddleRow).Holds :=
  row3_holds_of_middle_gap Row3.gap_mesh

end Erdos361
