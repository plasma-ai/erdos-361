module

public import Erdos361.UpperBound.Rows.Row22.Assembly
public import Erdos361.UpperBound.Rows.Row22.ShortDonor
import Erdos361.UpperBound.Rows.Row4.Reduction
import Erdos361.UpperBound.Rows.Row22.FirstWindowCell
import Erdos361.UpperBound.Rows.Row22.StepThree
import Erdos361.UpperBound.Rows.Row22.Tiny
import Erdos361.UpperBound.Rows.Row22.UnitWedge
import Erdos361.UpperBound.Rows.Row22.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 22 from the unit donor wedge -/

@[expose] public section

open Filter

namespace Erdos361.Row22

/-- The window range and the unsaturated short donor complete row 22 once row 4 is supplied. -/
theorem holds_of_windows_and_large_gaps
    (hrow4 : (⟨4620, 23 / 60, 23 / 60, 0, 1 / 12⟩ : MiddleRow).Holds)
    (hwindows : Range (1 / 285) (1 / 24)) (hgaps : LargeGaps) :
    (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds :=
  holds_of_ranges hrow4 tiny hwindows (large_of_gaps hgaps)

/-- The window range and the two residual donor cases complete row 22 once row 4 is supplied. -/
theorem holds_of_windows_and_donor_gaps
    (hrow4 : (⟨4620, 23 / 60, 23 / 60, 0, 1 / 12⟩ : MiddleRow).Holds)
    (hwindows : Range (1 / 285) (1 / 24)) (hgap : LargeDonorGaps) :
    (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds :=
  holds_of_windows_and_large_gaps hrow4 hwindows (large_gaps_of_donors hgap)

/-- Row 22 follows from the window range and the two residual donor cases. -/
theorem holds_of_windows_and_donors
    (hwindows : Range (1 / 285) (1 / 24)) (hgap : LargeDonorGaps) :
    (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds :=
  holds_of_windows_and_donor_gaps Row4.holds hwindows hgap

/-- The first window cell leaves only the subsequent window cells and the two donor cases. -/
theorem holds_of_remaining_windows_and_donors
    (hwindows : Range (3257 / 912000) (1 / 24)) (hgap : LargeDonorGaps) :
    (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds := by
  refine holds_of_windows_and_donors ?_ hgap
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  rcases le_or_gt a (3257 / 912000) with ha | ha
  · exact firstWindowCell U S P a s hP hclass hs₁ hs₂ ha₁ ha
  · exact hwindows U S P a s hP hclass hs₁ hs₂ ha.le ha₂

/-- The completed window cover leaves the two short-donor cases. -/
theorem holds_of_donors (hgap : LargeDonorGaps) :
    (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds :=
  holds_of_windows_and_donors windows hgap

/-- The second-window subdivision and the unit wedge bound settle the two short donors. -/
private theorem largeDonorGaps : LargeDonorGaps := by
  intro U S P a s b d ρ hP hclass hs₁ hs₂ ha₁ ha₂ hpack hunsat hp htype _ hbc _ hw₁ hw₂ hfill
  rcases htype with ⟨rfl, hρ, hthree⟩ | ⟨rfl, hwedge⟩
  · by_contra! hex
    refine stepThree_donor_false (p := P (s - 2 * a)) (w := b - a) {
      profile := hP
      divisible := hclass.mono fun _ h => h.1
      residue := hρ
      cutoff_lo := hs₁
      cutoff_hi := hs₂
      scale_lo := ha₁.le
      scale_hi := ha₂.le
      scale_ceiling := hthree.le
      unsaturated := hunsat
      donor_mass := rfl
      mass_lower := hp.le
      span_lower := by simpa using hw₁
      span_upper := by norm_num at hw₂; linarith only [hw₂]
      span_cutoff := by linarith only [hbc]
      excess := hex
      fill := ?_
    }
    intro k hk lo hi hlo hhi
    exact hfill k hk lo hi (by norm_num; linarith only [hlo])
      (by norm_num [Nat.cast_sub hk]; linarith only [hhi])
  · exact unitWedge_le hP (hclass.mono fun _ h => h.1) hs₁ hs₂ hwedge.le hpack.le

/-- Row 22 holds throughout its cutoff interval. -/
theorem holds : (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds :=
  holds_of_donors largeDonorGaps

end Erdos361.Row22
