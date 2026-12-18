module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row3.Central
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.Row3.LateGrowth
import Erdos361.UpperBound.Rows.Row3.Ninefold

/-! # Row 3: range D

On multiples of `60060`, a least positive member of scale `a ∈ [1099/20000, 327/5000]` leaves
at most `μ = 3/55` of positive members through `c = 67/220`. The four closed pieces are the
central grid below `c/5` (`Central.late_low`), double growth through `24/385`
(`DoubleGrowth.late_double`), the ninefold test through `108/1705` (`Ninefold.late_nine`) and
the sixfold test with its growth comparison through `327/5000` (`LateGrowth.late_final`). -/

@[expose] public section

namespace Erdos361.Row3

/-- **Range D**. -/
theorem late : ScaledPrefixBound 60060 (67 / 220) (3 / 55) (1099 / 20000) (327 / 5000) :=
  Shared.scaledPrefixBound_of_profiles fun _ _ _ a hP hS _ haLo haHi hlt => by
    have h60060 := hS.mono fun _ h => h.1
    refine (not_le.mpr hlt) ?_
    rcases le_total a (67 / 1100) with h₁ | h₁
    · exact late_low hP h60060 haLo h₁
    rcases le_total a (24 / 385) with h₂ | h₂
    · exact late_double hP h60060 h₁ h₂
    rcases le_total a (108 / 1705) with h₃ | h₃
    · exact late_nine hP h60060 h₂ h₃
    · exact late_final hP h60060 h₃ haHi

end Erdos361.Row3
