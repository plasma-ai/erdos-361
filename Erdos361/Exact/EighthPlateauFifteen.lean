module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauFifteenLow
import Erdos361.Exact.EighthPlateauFifteenHigh

/-! # Excluding minima from one fifteenth to three fortieths -/

@[expose] public section

namespace Erdos361.Reciprocal

theorem eighth_plateau_fifteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (hl : 1 / 15 ≤ a) (hu : a < 3 / 40) (hc : LongThirdCap U S P) : False := by
  rcases le_total a (69 / 1000) with h | h
  · exact eighth_plateau_fifteen_low D hl h hc
  · exact eighth_plateau_fifteen_high D h hu hc

end Erdos361.Reciprocal
