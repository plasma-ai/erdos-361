module

public import Erdos361.UpperBound.Rows.Row23.ShallowWindows
import Erdos361.UpperBound.Rows.Row5.Mid

/-! # The closed Row 23 ramp -/

@[expose] public section

namespace Erdos361.Row23

theorem holds : (⟨420, 21 / 50, 71 / 168, 5 / 11, -1 / 11⟩ : MiddleRow).Holds :=
  holds_of_middle_bounds Row5.middleBounds

end Erdos361.Row23
