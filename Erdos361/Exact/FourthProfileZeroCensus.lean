module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.Exact.FourthProfileZeroCensusBounds
import Mathlib.Tactic.Ring

/-! # The strict fourfold census at cutoff 7/30 -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- No normalized quotient of order at most 63 attains the fourth-join mass. -/
theorem fourth_profile_zero_census : FourthZeroCensus := by
  intro e b _ A a w he hb hbe hdvd hgcd h0 hmiss haper ha hw
  have h := Certificates.Row0Missing13.missing13_width_strict he hb hbe hdvd hgcd h0 hmiss haper
    ha ⟨hw.nonneg, hw.offSupport, hw.site, hw.translation, hw.disjunction⟩
  exact h.trans_eq (by ring)

end Erdos361.Reciprocal
