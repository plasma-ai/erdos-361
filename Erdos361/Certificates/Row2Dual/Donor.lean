module

public import Erdos361.Certificates.Row2Dual.Data
public import Erdos361.Certificates.Row20Joint.DonorData

/-! # Donor suffixes of the 4620 fixed dual -/

@[expose] public section

namespace Erdos361.Row2.Dual

open Row20.Joint

/-- Check the fixed donor rows using multiples of 4620. -/
def fixedDonorCellsOK (cells : List Cell) : Bool :=
  cells.all fun c => c.rows.all fun r => !isDonorRow r || donorRowOKFor 4620 37 c r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells0_ok : fixedDonorCellsOK cells0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells1_ok : fixedDonorCellsOK cells1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells2_ok : fixedDonorCellsOK cells2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells3_ok : fixedDonorCellsOK cells3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells4_ok : fixedDonorCellsOK cells4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells5_ok : fixedDonorCellsOK cells5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells6_ok : fixedDonorCellsOK cells6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedDonorCells7_ok : fixedDonorCellsOK cells7 = true := by decide +kernel

private theorem fixedDonorCellsOK_append (cs ds : List Cell) :
    fixedDonorCellsOK (cs ++ ds) = (fixedDonorCellsOK cs && fixedDonorCellsOK ds) := by
  simp [fixedDonorCellsOK, List.all_append]

/-- Every donor of the fixed dual passes the checker. -/
theorem fixedDonorCells_ok : fixedDonorCellsOK cells = true := by
  simp only [cells, fixedDonorCellsOK_append, fixedDonorCells0_ok, fixedDonorCells1_ok,
    fixedDonorCells2_ok, fixedDonorCells3_ok, fixedDonorCells4_ok, fixedDonorCells5_ok,
    fixedDonorCells6_ok, fixedDonorCells7_ok, Bool.and_self]

/-- The fixed dual includes 76 donor suffixes. -/
theorem fixedDonorCount : (cells.flatMap fun c => c.rows.filter isDonorRow).length = 76 := by
  decide +kernel

/-- The row index identifies a checked donor row in every fixed cell. -/
theorem fixedDonorRow_checked {c : Cell} (hc : c ∈ cells) {r : Row} (hr : r ∈ c.rows)
    (hd : isDonorRow r = true) : donorRowOKFor 4620 37 c r = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp fixedDonorCells_ok c hc) r hr
  simpa [hd] using h

end Erdos361.Row2.Dual
