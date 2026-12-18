module

public import Erdos361.UpperBound.Rows.Row25.Assembly
import Erdos361.UpperBound.Rows.Row25.G22
import Erdos361.UpperBound.Rows.Row25.HighAssembly
import Erdos361.UpperBound.Rows.Row25.LowerWedgeAssembly
import Erdos361.UpperBound.Rows.Row25.Shallow
import Erdos361.UpperBound.Rows.Row25.UpperRatioAssembly

/-! # Row 25 of the middle upper-bound table

The shallow, G22, lower-wedge, upper-ratio, and High comparisons cover every
least scale below `1/10`. Trim covers the remaining scales.
-/

@[expose] public section

namespace Erdos361.Row25

/-- On multiples of `4620`, Row 25 gives the bound `(3s - 1/4)/13`
throughout `41/180 ≤ s ≤ 47/200`. -/
theorem holds : (⟨4620, 41 / 180, 47 / 200, 3 / 13, -1 / 52⟩ : MiddleRow).Holds :=
  holds_of_inputs {
    shallow := fun _ hs hs' => scaled_shallow hs hs'
    g22E := fun _ hs hs' => scaled_g22E hs hs'
    lowerWedge := fun _ hs hs' => scaled_lowerWedge hs hs'
    upperRatio := fun _ hs hs' => scaled_upperRatio hs hs'
    high := fun _ hs hs' => scaled_high hs hs'
  }

end Erdos361.Row25
