module

public import Erdos361.Certificates.Row20Joint.Data
public import Erdos361.Certificates.Row20Joint.Donor

/-! # Donor suffixes in the fixed and moving cells of Row 20 -/

@[expose] public section

namespace Erdos361.Row20.Joint

/-- Donor rows have index at least `300`. -/
def isDonorRow (r : Row) : Bool := decide (300 ≤ r.index)

/-- Check every donor in a block of cells. -/
def donorCellsOK (cells : List Cell) : Bool :=
  cells.all fun c => c.rows.all fun r => !isDonorRow r || donorRowOK c r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells0_ok : donorCellsOK cells0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells1_ok : donorCellsOK cells1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells2_ok : donorCellsOK cells2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells3_ok : donorCellsOK cells3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells4_ok : donorCellsOK cells4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells5_ok : donorCellsOK cells5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells6_ok : donorCellsOK cells6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells7_ok : donorCellsOK cells7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells8_ok : donorCellsOK cells8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem donorCells9_ok : donorCellsOK cells9 = true := by decide +kernel

private theorem donorCellsOK_append (cs ds : List Cell) :
    donorCellsOK (cs ++ ds) = (donorCellsOK cs && donorCellsOK ds) := by
  simp [donorCellsOK, List.all_append]

/-- Every donor suffix in the joint cells passes the affine checker. -/
theorem donorCells_ok : donorCellsOK cells = true := by
  simp only [cells, donorCellsOK_append, donorCells0_ok, donorCells1_ok, donorCells2_ok,
    donorCells3_ok, donorCells4_ok, donorCells5_ok, donorCells6_ok, donorCells7_ok,
    donorCells8_ok, donorCells9_ok, Bool.and_self]

/-- The joint cells have 183 donors, including 101 in the final slab. -/
theorem donorCounts :
    (cells.flatMap fun c => c.rows.filter isDonorRow).length = 183 ∧
    ((slab22.select cells).flatMap fun c => c.rows.filter isDonorRow).length = 101 := by
  decide +kernel

/-- The row index identifies a checked donor row in every joint cell. -/
theorem donorRow_checked {c : Cell} (hc : c ∈ cells) {r : Row} (hr : r ∈ c.rows)
    (hd : isDonorRow r = true) : donorRowOK c r = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp donorCells_ok c hc) r hr
  simpa [hd] using h

end Erdos361.Row20.Joint
