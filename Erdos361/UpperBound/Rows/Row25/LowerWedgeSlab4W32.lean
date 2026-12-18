module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4W32.Block00
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4W32.Block01
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4W32.Block02
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4W32.Block03
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4W32.Block04

/-! # Selected W32 recipes for lower-wedge cutoff slab 5 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The W32 recipe records indexed by cell and dual row. -/
def lowerWedgeSlab4W32 : List ((ℕ × ℕ) × LowerWedgeW32Recipe) :=
  lowerWedgeSlab4W32Block00 ++
  lowerWedgeSlab4W32Block01 ++
  lowerWedgeSlab4W32Block02 ++
  lowerWedgeSlab4W32Block03 ++
  lowerWedgeSlab4W32Block04

/-- Check the word geometry, ledger coefficients and finite-order caps. -/
theorem lowerWedgeSlab4W32_checked : lowerWedgeSlab4W32.all (lowerWedgeW32At lowerWedgeSlab4) = true := by
  simp only [lowerWedgeSlab4W32, List.all_append,
    lowerWedgeSlab4W32Block00_checked,
    lowerWedgeSlab4W32Block01_checked,
    lowerWedgeSlab4W32Block02_checked,
    lowerWedgeSlab4W32Block03_checked,
    lowerWedgeSlab4W32Block04_checked, Bool.and_self]

end Erdos361.Row25
