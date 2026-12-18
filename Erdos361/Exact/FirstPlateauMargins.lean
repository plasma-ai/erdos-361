module

public import Erdos361.Exact.FirstPlateauChecks

/-! # Uniform margins in the selected scale cells -/

@[expose] public section

namespace Erdos361.Row1.FirstPlateau

open Certificates Certificates.Row1Middle Certificates.MovingCells

private theorem witnesses0 : cells0.all strictRows = true := by
  decide +kernel

private theorem witnesses1 : cells1.all strictRows = true := by
  decide +kernel

private theorem witnesses2 : cells2.all strictRows = true := by
  decide +kernel

private theorem witnesses3 : cells3.all strictRows = true := by
  decide +kernel

private theorem witnesses4 : cells4.all strictRows = true := by
  decide +kernel

private theorem witnesses5 : cells5.all strictRows = true := by
  decide +kernel

private theorem witnesses6 : cells6.all strictRows = true := by
  decide +kernel

private theorem witnesses7 : cells7.all strictRows = true := by
  decide +kernel

private theorem witnesses8 : cells8.all strictRows = true := by
  decide +kernel

private theorem witnesses9 : cells9.all strictRows = true := by
  decide +kernel

private theorem witnesses10 : cells10.all strictRows = true := by
  decide +kernel

private theorem witnesses11 : cells11.all strictRows = true := by
  decide +kernel

/-- Exact witnesses for all selected comparisons in the middle cells. -/
theorem rows_checked : cells.all strictRows = true := by
  simp only [cells, List.all_append, witnesses0, witnesses1, witnesses2, witnesses3, witnesses4, witnesses5,
    witnesses6, witnesses7, witnesses8, witnesses9, witnesses10, witnesses11, Bool.and_self]


theorem cells_checked : cells.all (fun c => cellOK (strictCell c)) = true := by
  decide +kernel

end Erdos361.Row1.FirstPlateau
