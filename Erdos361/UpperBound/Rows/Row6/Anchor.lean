module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A5.Main
import Erdos361.UpperBound.Shared.Scaled

/-! # Row 6 above the scale `17/133`

Anchor A5 restricted to multiples of `4620` gives the row bound `P(37/84) ≤ 3/28` for least
members of scale `a ≥ 17/133`, so row 6 holds once the scales below `17/133` are bounded. -/

@[expose] public section

namespace Erdos361.Row6

/-- **Row 6 above `17/133`.** Anchor A5 on multiples of `4620`. -/
theorem range_A5 : ScaledPrefixBound 4620 (37 / 84) (3 / 28) (17 / 133) 1 :=
  A5.scaledPrefixBound.restrict (by norm_num)

/-- **Row 6 from its lower scales.** A bound for least members of scale at most `17/133` gives
row 6 of the middle table. -/
theorem holds_of_lower (h : ScaledPrefixBound 4620 (37 / 84) (3 / 28) 0 (17 / 133)) :
    (⟨4620, 37 / 84, 37 / 84, 0, 3 / 28⟩ : MiddleRow).Holds := by
  rw [middleRow_point_iff]
  have hall : ScaledPrefixBound 4620 (37 / 84) (3 / 28) 0 1 :=
    ScaledPrefixBound.of_cover fun a ha₀ ha₁ => by
      rcases le_total a (17 / 133) with h' | h'
      · exact ⟨0, 17 / 133, ha₀, h', h⟩
      · exact ⟨17 / 133, 1, h', ha₁, range_A5⟩
  have hrow := hall.middleThreshold le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  push_cast
  exact hrow

end Erdos361.Row6
