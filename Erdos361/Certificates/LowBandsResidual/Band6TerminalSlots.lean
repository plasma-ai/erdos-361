module

public import Erdos361.Certificates.LowBandsResidual.Band6Slots

/-! # Checked slot caps for the band-six terminal leaves -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

/-- Both sets of row caps are justified by the frozen profile for each terminal-word cell. -/
theorem band6TerminalCells_slots_checked : band6TerminalCells.all (fun c =>
    c.diverging.slotsOK c false && c.fixed.slotsOK c true) = true := by
  decide +kernel

/-- The slot check for either branch of a recorded terminal-word cell. -/
theorem band6TerminalCells_slotsOK {c : Band6TerminalCell} (hc : c ∈ band6TerminalCells)
    (fixed : Bool) :
    (cond fixed c.fixed c.diverging).slotsOK c fixed = true := by
  have h := List.all_eq_true.mp band6TerminalCells_slots_checked c hc
  simp only [Bool.and_eq_true] at h
  cases fixed
  · exact h.1
  · exact h.2

/-- The bounded-top case of the donor leaf has the recorded ordinary box cap. -/
theorem band6TerminalDonorCell_fixed_slotsOK :
    band6TerminalDonorCell.fixed.slotsOK band6TerminalDonorCell true = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsResidual
