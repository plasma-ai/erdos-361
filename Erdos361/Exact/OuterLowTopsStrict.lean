module

public import Erdos361.Exact.OuterLowTopsStrictBounds
import Erdos361.Exact.OuterLowTopsSix
import Erdos361.Exact.OuterLowTopsSeven
import Erdos361.Exact.OuterLowTopsEight
import Erdos361.Exact.OuterLowTopsNine

/-! # Certified strict budgets for the four low bands -/

@[expose] public section

namespace Erdos361.Reciprocal

theorem outer_low_tops_strict_caps : OuterLowStrictCaps where
  top6 := outer_low_top_six
  top7 := outer_low_top_seven
  top8 := outer_low_top_eight
  top9 := outer_low_top_nine
  shifted6 := outer_low_shifted_six
  shifted7 := outer_low_shifted_seven
  shifted8 := outer_low_shifted_eight
  shifted9 := outer_low_shifted_nine

end Erdos361.Reciprocal
