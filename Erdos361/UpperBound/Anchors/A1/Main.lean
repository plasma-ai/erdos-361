module

public import Erdos361.UpperBound.Anchors.A1.ShortPrefix
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Bridge
import Erdos361.UpperBound.Anchors.A1.FiveLabel
import Erdos361.UpperBound.Anchors.A1.Large
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.Anchors.A1.ThreeLev
import Erdos361.UpperBound.Anchors.A1.TwoOddStep

/-! # Anchor A1

On multiples of `420`, a least positive member of scale `a ≥ 327/5000` leaves at most `μ = 3/55`
of positive members through `c = 67/220`. The five closed ranges of `a` are A1.5
(`ShortPrefix.five` with `Sixfold.sixfold` and `FiveLabel.fiveStep`), A1.4 (`Bridge.four`), A1.3
(`ThreeLev.three`), A1.2 (`TwoOddStep.two`) and A1.1 (`Large.large`). -/

@[expose] public section

namespace Erdos361.A1

/-- **Anchor A1.** -/
theorem scaledPrefixBound (aHi : ℝ) :
    ScaledPrefixBound 420 (67 / 220) (3 / 55) (327 / 5000) aHi :=
  ScaledPrefixBound.of_cover fun a ha _ => by
    rcases le_total a (4 / 55) with h₁ | h₁
    · exact ⟨_, _, ha, h₁, five sixfold fiveStep⟩
    rcases le_total a (19 / 220) with h₂ | h₂
    · exact ⟨_, _, h₁, h₂, four⟩
    rcases le_total a (6 / 55) with h₃ | h₃
    · exact ⟨_, _, h₂, h₃, three _ le_rfl⟩
    rcases le_total a (153 / 1100) with h₄ | h₄
    · exact ⟨_, _, h₃, h₄, two⟩
    · exact ⟨_, _, h₄, le_rfl, large a⟩

end Erdos361.A1
