module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block00
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block01
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block02
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block03
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block04
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block05
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block06
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block07
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3W32.Block08

/-! # Selected W32 recipes for lower-wedge cutoff slab 4 -/

@[expose] public section

namespace Erdos361.Row25

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The W32 recipe records indexed by cell and dual row. -/
def lowerWedgeSlab3W32 : List ((ℕ × ℕ) × LowerWedgeW32Recipe) :=
  lowerWedgeSlab3W32Block00 ++
  lowerWedgeSlab3W32Block01 ++
  lowerWedgeSlab3W32Block02 ++
  lowerWedgeSlab3W32Block03 ++
  lowerWedgeSlab3W32Block04 ++
  lowerWedgeSlab3W32Block05 ++
  lowerWedgeSlab3W32Block06 ++
  lowerWedgeSlab3W32Block07 ++
  lowerWedgeSlab3W32Block08

/-- Check the word geometry, ledger coefficients and finite-order caps. -/
theorem lowerWedgeSlab3W32_checked : lowerWedgeSlab3W32.all (lowerWedgeW32At lowerWedgeSlab3) = true := by
  simp only [lowerWedgeSlab3W32, List.all_append,
    lowerWedgeSlab3W32Block00_checked,
    lowerWedgeSlab3W32Block01_checked,
    lowerWedgeSlab3W32Block02_checked,
    lowerWedgeSlab3W32Block03_checked,
    lowerWedgeSlab3W32Block04_checked,
    lowerWedgeSlab3W32Block05_checked,
    lowerWedgeSlab3W32Block06_checked,
    lowerWedgeSlab3W32Block07_checked,
    lowerWedgeSlab3W32Block08_checked, Bool.and_self]

end Erdos361.Row25
