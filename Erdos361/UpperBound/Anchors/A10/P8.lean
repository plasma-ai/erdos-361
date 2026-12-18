module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A10.P8Exterior
import Erdos361.UpperBound.Anchors.A10.P8Fragment
import Erdos361.UpperBound.Anchors.A10.P8High
import Erdos361.UpperBound.Anchors.A10.P8Late
import Erdos361.UpperBound.Anchors.A10.P8Low
import Erdos361.UpperBound.Anchors.A10.P8Sample
import Mathlib.Tactic.Linarith

/-! # The P8 restricted anchor on multiples of sixty -/

@[expose] public section

namespace Erdos361.A10

/-- The P8 bound through `2/7` holds when the limiting least scale is at least `1/15`. -/
theorem p8_scaled : ScaledPrefixBound 60 (2 / 7) (3 / 56) (1 / 15) (2 / 7) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha _ hm
  by_cases hlow : a ≤ 27 / 308
  · exact hm.not_ge (p8_low_scaled.profile_le hP hS ha hlow)
  by_cases hlate : a ≤ 13 / 140
  · exact hm.not_ge (p8_late_profile hP hS (le_of_lt (lt_of_not_ge hlow)) hlate)
  by_cases hfragment : a ≤ 3 / 28
  · have hpair := p8_sample_cap hP hS ha hfragment hm
    exact hm.not_ge (p8_fragment_le_of_pair hP (le_of_lt (lt_of_not_ge hlate)) hfragment hpair)
  by_cases hhigh : a ≤ 1 / 8
  · exact hm.not_ge (p8_high_profile hP hS (le_of_lt (lt_of_not_ge hfragment)) hhigh)
  exact hm.not_ge (p8_exterior_profile hP (hS.mono fun _ hn => hn.1) (le_of_lt (lt_of_not_ge hhigh)))

end Erdos361.A10
