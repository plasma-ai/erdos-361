module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5W32.Block00
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5W32.Block01
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5W32.Block02
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5W32.Block03
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5W32.Block04

/-! # Selected W32 recipes for lower-wedge cutoff slab 6 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The W32 recipe records indexed by cell and dual row. -/
def lowerWedgeSlab5W32 : List ((ℕ × ℕ) × LowerWedgeW32Recipe) :=
  lowerWedgeSlab5W32Block00 ++
  lowerWedgeSlab5W32Block01 ++
  lowerWedgeSlab5W32Block02 ++
  lowerWedgeSlab5W32Block03 ++
  lowerWedgeSlab5W32Block04

/-- Check the word geometry, ledger coefficients and finite-order caps. -/
theorem lowerWedgeSlab5W32_checked : lowerWedgeSlab5W32.all (lowerWedgeW32At lowerWedgeSlab5) = true := by
  simp only [lowerWedgeSlab5W32, List.all_append,
    lowerWedgeSlab5W32Block00_checked,
    lowerWedgeSlab5W32Block01_checked,
    lowerWedgeSlab5W32Block02_checked,
    lowerWedgeSlab5W32Block03_checked,
    lowerWedgeSlab5W32Block04_checked, Bool.and_self]

end Erdos361.Row25
