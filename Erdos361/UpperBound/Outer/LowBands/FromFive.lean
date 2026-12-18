module

public import Erdos361.UpperBound.AllCutoffAssembly
public import Erdos361.UpperBound.Outer.LowBands.Main
import Erdos361.UpperBound.Outer.LowBands.Band6Upper
import Erdos361.UpperBound.Outer.LowBands.Band7Upper
import Erdos361.UpperBound.Outer.LowBands.Band8Upper
import Erdos361.UpperBound.Outer.LowBands.Band9Upper

/-! # Completion of the outer range from band five -/

@[expose] public section

namespace Erdos361

/-- Band five suffices for the outer upper bound through `1/5`. -/
theorem outerThroughFifthSemigroupUpper_of_bandFive (hfive : SemigroupUpperOnBand 5) :
    OuterThroughFifthSemigroupUpper := by
  apply outerThroughFifthSemigroupUpper_of_lowBands
  apply outerLowBandsSemigroupUpper_of_bands
  intro k hk hk'
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact hfive
  · exact semigroupUpperOnBand_six
  · exact semigroupUpperOnBand_seven
  · exact semigroupUpperOnBand_eight
  · exact semigroupUpperOnBand_nine

/-- The middle-row bounds and band five give the explicit coefficient at every positive cutoff. -/
theorem generalLeadingTerm_of_rowsAfterFive_and_bandFive
    (hrows : ∀ r ∈ middleRowsAfterFive, r.Holds) (hfive : SemigroupUpperOnBand 5) :
    GeneralLeadingTerm :=
  generalLeadingTerm_of_rowsAfterFive_and_outerUpper hrows
    (outerThroughFifthSemigroupUpper_of_bandFive hfive)

end Erdos361
