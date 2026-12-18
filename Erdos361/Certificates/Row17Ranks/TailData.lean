module

public import Erdos361.Certificates.Row17Ranks.TailChecker

/-! # Generated breakpoint and endpoint checks for the Row 17 rank tail -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The checked repeat threshold for 6 copies. -/
theorem repeat6_ok : repeatOK 6 (.ofFrac 1 7) = true := by decide +kernel

/-- The checked repeat threshold for 5 copies. -/
theorem repeat5_ok : repeatOK 5 (.ofFrac 2 13) = true := by decide +kernel

/-- The checked repeat threshold for 4 copies. -/
theorem repeat4_ok : repeatOK 4 (.ofFrac 2 11) = true := by decide +kernel

/-- The checked repeat threshold for 3 copies. -/
theorem repeat3_ok : repeatOK 3 (.ofFrac 2 9) = true := by decide +kernel

/-- The large-order envelope passes at the lower cutoff. -/
theorem peakLow_ok : peakOK (.ofFrac 13 36) (.ofFrac 1 12) = true := by decide +kernel

/-- The large-order envelope passes at the upper cutoff. -/
theorem peakHigh_ok : peakOK (.ofFrac 2 5) (.ofFrac 1 10) = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
