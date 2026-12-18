module

public import Erdos361.Certificates.Row24Phase.Cover
public import Erdos361.Certificates.Row24Phase.BxData01

/-! # Band Bx of the row 24 signed-phase cells

The 3 cells of band Bx with their trapezoids, all checked.

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

/-- The cells of band Bx with their trapezoids. -/
def bandBx : List (Cell × List Piece) := [
  (cellBx_0, cellBx_0_pieces), (cellBx_1, cellBx_1_pieces), (cellBx_2, cellBx_2_pieces)]

/-- Every cell and trapezoid of band Bx passes. -/
theorem bandBx_ok : bandBx.all (fun cp => cp.1.headOK && cp.2.all cp.1.pieceOK) = true := by
  simp only [bandBx, List.all_cons, List.all_nil,
    cellBx_0_head, cellBx_0_pieces_ok, cellBx_1_head, cellBx_1_pieces_ok,
    cellBx_2_head, cellBx_2_pieces_ok, Bool.and_self]

end Erdos361.Certificates.Row24Phase
