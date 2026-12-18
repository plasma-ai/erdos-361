module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.LongThirdPair
import Mathlib.Tactic.NormNum

/-! # Window pairs on the plateau starting at three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The gap to the next cutoff bounds every pair of windows at
every positive period of the monoid. -/
theorem eighth_plateau_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s) :
    LongThirdCap U S P :=
  long_third_pair_of_gap D.hP D.hS ((by norm_num : (1 : ℝ) / 3 ≤ 3 / 8).trans D.hl)
    D.hu D.hm D.hgap

end Erdos361.Reciprocal
