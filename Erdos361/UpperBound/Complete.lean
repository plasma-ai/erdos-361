module

public import Erdos361.UpperBound.FullStatementBridge
import Erdos361.UpperBound.MiddleRowsRemaining
import Erdos361.UpperBound.Outer.LowBands.Band5Verified
import Erdos361.UpperBound.Outer.LowBands.FromFive

/-! # The explicit leading term at every positive cutoff -/

@[expose] public section

namespace Erdos361

/-- The middle and outer bounds prove the asymptotic for the finite construction maximum. -/
theorem generalLeadingTerm : GeneralLeadingTerm :=
  generalLeadingTerm_of_middle_and_outerUpper middleLeadingTerm
    (outerThroughFifthSemigroupUpper_of_bandFive semigroupUpperOnBand_five)

end Erdos361
