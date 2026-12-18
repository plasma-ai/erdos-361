module

public import Erdos361.Certificates.A10.P7Ranks.Checker

/-! # Generated finite bounds for the P7 repeat ranks -/

@[expose] public section

namespace Erdos361.Certificates.A10.P7Ranks

/-- Maximum support ranks in order of increasing odd quotient order from 7 to 69. -/
def maxRanks : List ℕ := [1, 2, 2, 3, 0, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 9, 10, 10, 11, 11, 13, 12, 13, 14, 14, 14, 15, 17, 16, 16, 17]

/-- Each finite order record certifies its repeat-width sum and its support cap. -/
theorem maxRanks_ok : ordersOK maxRanks = true := by decide +kernel

end Erdos361.Certificates.A10.P7Ranks
