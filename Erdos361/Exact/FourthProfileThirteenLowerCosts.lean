module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab0
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab1
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab2
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5

/-! # Strict rational costs for the six lower-wedge slabs -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row25 Certificates.Row3Gap

/-- The objective includes the charge for moving to the nine-period seam. -/
def fourthThirteenStrict (cr : LowerWedgeCell × List Row) : Bool :=
  decide ((cr.2.map fun r => r.weight * r.cap).sum + cr.1.fee < 3 / 13 * cr.1.slo - 1 / 52)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem fourth_thirteen_strict0 : lowerWedgeSlab0.all fourthThirteenStrict = true := by
  decide +kernel

theorem fourth_thirteen_strict1 : lowerWedgeSlab1.all fourthThirteenStrict = true := by
  decide +kernel

theorem fourth_thirteen_strict2 : lowerWedgeSlab2.all fourthThirteenStrict = true := by
  decide +kernel

theorem fourth_thirteen_strict3 : lowerWedgeSlab3.all fourthThirteenStrict = true := by
  decide +kernel

theorem fourth_thirteen_strict4 : lowerWedgeSlab4.all fourthThirteenStrict = true := by
  decide +kernel

theorem fourth_thirteen_strict5 : lowerWedgeSlab5.all fourthThirteenStrict = true := by
  decide +kernel

end Erdos361.Reciprocal
