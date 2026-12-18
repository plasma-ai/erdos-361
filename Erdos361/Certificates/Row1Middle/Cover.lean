module

public import Erdos361.Certificates.Row1Middle.Data0
public import Erdos361.Certificates.Row1Middle.Data1
public import Erdos361.Certificates.Row1Middle.Data2
public import Erdos361.Certificates.Row1Middle.Data3
public import Erdos361.Certificates.Row1Middle.Data4
public import Erdos361.Certificates.Row1Middle.Data5
public import Erdos361.Certificates.Row1Middle.Data6
public import Erdos361.Certificates.Row1Middle.Data7
public import Erdos361.Certificates.Row1Middle.Data8
public import Erdos361.Certificates.Row1Middle.Data9
public import Erdos361.Certificates.Row1Middle.Data10
public import Erdos361.Certificates.Row1Middle.Data11
public import Erdos361.Certificates.MovingCells.Sound

/-! # Exact cover and dual costs for the Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

open MovingCells

/-- The selected cells in increasing scale order. -/
def cells : List ScaleCell :=
  cells0 ++ cells1 ++ cells2 ++ cells3 ++ cells4 ++ cells5 ++ cells6 ++ cells7 ++ cells8 ++ cells9 ++ cells10 ++ cells11

/-- The fixed-cutoff slab for the selected cells. -/
def slab : Slab := ⟨79 / 280, 79 / 280, cells.map ScaleCell.cell⟩

/-- Column loads, costs, bin reach and the scale cover are all checked. -/
theorem slab_checked : slabOK (227911 / 10329634) (59 / 1000) slab = true := by
  decide +kernel

private theorem witnesses0 : cells0.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses1 : cells1.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses2 : cells2.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses3 : cells3.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses4 : cells4.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses5 : cells5.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses6 : cells6.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses7 : cells7.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses8 : cells8.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses9 : cells9.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses10 : cells10.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

private theorem witnesses11 : cells11.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  decide +kernel

/-- Exact witnesses for all selected comparisons in the middle cells. -/
theorem rowWitnesses_checked : cells.all (fun c => c.rows.all (rowWitnessOK c)) = true := by
  simp only [cells, List.all_append, witnesses0, witnesses1, witnesses2, witnesses3, witnesses4, witnesses5,
    witnesses6, witnesses7, witnesses8, witnesses9, witnesses10, witnesses11, Bool.and_self]

/-- Every selected cell starts at or above the beginning of the middle-scale interval. -/
theorem cellLowers_checked : cells.all (fun c => NQ.le (227911 / 10329634) c.lo) = true := by
  decide +kernel

end Erdos361.Certificates.Row1Middle
