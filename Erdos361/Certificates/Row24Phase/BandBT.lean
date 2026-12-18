module

public import Erdos361.Certificates.Row24Phase.Cover
public import Erdos361.Certificates.Row24Phase.BTData01

/-! # Band BT of the row 24 signed-phase cells

The 3 cells of band BT with their trapezoids, all checked.

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

/-- The cells of band BT with their trapezoids. -/
def bandBT : List (Cell × List Piece) := [
  (cellBT_0, cellBT_0_pieces), (cellBT_1, cellBT_1_pieces), (cellBT_2, cellBT_2_pieces)]

/-- Every cell and trapezoid of band BT passes. -/
theorem bandBT_ok : bandBT.all (fun cp => cp.1.headOK && cp.2.all cp.1.pieceOK) = true := by
  simp only [bandBT, List.all_cons, List.all_nil,
    cellBT_0_head, cellBT_0_pieces_ok, cellBT_1_head, cellBT_1_pieces_ok,
    cellBT_2_head, cellBT_2_pieces_ok, Bool.and_self]

end Erdos361.Certificates.Row24Phase
