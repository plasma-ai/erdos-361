module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinSmallLowEdge
import Erdos361.Exact.EighthJoinSmallLowFour
import Erdos361.Exact.EighthJoinSmallLowSeven
import Erdos361.Exact.EighthJoinSmallLowSix

/-! # Minimum scales from one twenty-fourth to one twelfth at the switch -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The window bounds exclude the whole range. At the equality scale
one eighteenth, a full final interval enables two more projected words. -/
theorem eighth_join_small_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 24 ≤ a) (hu : a < 1 / 12) (hc : LongThirdCap U S P) : False := by
  rcases lt_or_ge a (1 / 19) with h₁ | h₁
  · exact eighth_join_small_low_seven D hl h₁ hc
  rcases lt_or_ge a (1 / 15) with h₂ | h₂
  · by_cases h : a = 1 / 18
    · subst a
      exact eighth_join_low_edge D hc (eighth_join_small_low_equality D hc)
    exact eighth_join_small_low_six D h₁ h₂ h hc
  exact eighth_join_small_low_four D h₂ hu hc

end Erdos361.Reciprocal
