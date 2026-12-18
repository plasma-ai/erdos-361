module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauNineteenLow
import Erdos361.Exact.EighthPlateauNineteenPower

/-! # Minimum scales between one nineteenth and five eighty-firsts -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Below one eighteenth use the new period from the residual
prefix. At and above one eighteenth use its tenfold projection. -/
theorem eighth_plateau_nineteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (hl : 1 / 19 ≤ a) (hu : a < 5 / 81) (hc : LongThirdCap U S P) : False := by
  rcases lt_or_ge a (1 / 18) with h | h
  · exact eighth_plateau_nineteen_low D hl h hc
  exact eighth_plateau_nineteen_high D h hu hc

end Erdos361.Reciprocal
