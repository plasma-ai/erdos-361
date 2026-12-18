module

public import Erdos361.Exact.EighthPlateauSmallSparse
import Erdos361.Exact.EighthPlateauFifteen
import Erdos361.Exact.EighthPlateauNineteen
import Erdos361.Exact.EighthPlateauTwelve

/-! # Excluding minimum scales below one tenth on the plateau -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At and above three eighths, the pair cap, sparse prefix bound
and mixed triple bound exclude every positive scale below one tenth. -/
theorem eighth_plateau_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (ha : a < 1 / 10) (hc : LongThirdCap U S P) (hp : Row17.SparsePrefix P (2 / 5))
    (ht : 1 / 12 ≤ a → 2 * windowMass P a s + windowMass P a (s - a) ≤ a) : False := by
  have hx := hc (leastPositive_actualPeriod D.hP D.ha)
  rcases lt_or_ge a (1 / 19) with h₁ | h₁
  · exact eighth_plateau_low D hx hp h₁
  rcases lt_or_ge a (5 / 81) with h₂ | h₂
  · exact eighth_plateau_nineteen D h₁ h₂ hc
  rcases lt_or_ge a (1 / 15) with h₃ | h₃
  · exact eighth_plateau_five D hx hp h₂ h₃
  rcases lt_or_ge a (3 / 40) with h₄ | h₄
  · exact eighth_plateau_fifteen D h₃ h₄ hc
  rcases lt_or_ge a (1 / 12) with h₅ | h₅
  · exact eighth_plateau_four D hx h₄ h₅
  exact eighth_plateau_twelve D h₅ ha hc (ht h₅)

end Erdos361.Reciprocal
