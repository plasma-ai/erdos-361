module

public import Erdos361.Certificates.T7CapRanks.Checker

/-!
# Knots of the ranks of the pair cap at 23/60

The knots of the cover of `[0, 5/18]` by cells, in units of `1/43758`:
0, 1/9, 2/17, 2/13, 2/11, 2/9, 3/11, 5/18.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7CapRanks

/-- The knots of the cells, in units of `1/43758`. -/
def knots : List ℕ := [0, 4862, 5148, 6732, 7956, 9724, 11934, 12155]

/-- The cells pass with the bound `2978449/36083520`. -/
theorem knots_ok : knotsOK 2978449 knots = true := by decide +kernel

end Erdos361.Certificates.T7CapRanks
