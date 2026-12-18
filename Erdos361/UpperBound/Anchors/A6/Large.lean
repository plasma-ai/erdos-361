module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A6.First
import Erdos361.UpperBound.Anchors.A6.High
import Erdos361.UpperBound.Anchors.A6.Receiver
import Erdos361.UpperBound.Anchors.A6.Terminal

/-! # Anchor A6 at large scales

On multiples of 420 with `a ≥ 5/46`, `P(10/23) ≤ 3/28`: the mixed triples cover `[5/46, 5/42]`
(`first_le`), the receiver `[5/42, 143/1127]` (`receiver_le`), the sixfold terminal
`[143/1127, 17/133]` (`terminal_le`) and anchor A5 the scales `a ≥ 17/133` (`profile_le_high`). -/

@[expose] public section

namespace Erdos361.A6

/-- **A6 at large scales.** On multiples of 420 with `a ≥ 5/46`, `P(10/23) ≤ 3/28`. -/
theorem profile_le_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 5 / 46 ≤ a) :
    P (10 / 23) ≤ 3 / 28 := by
  rcases le_total a (5 / 42) with h₁ | h₁
  · exact first_le hP h420 ha h₁
  rcases le_total a (143 / 1127) with h₂ | h₂
  · exact receiver_le hP h420 h₁ h₂
  rcases le_total a (17 / 133) with h₃ | h₃
  · exact terminal_le hP h420 h₂ h₃
  · exact profile_le_high hP h420 h₃

end Erdos361.A6
