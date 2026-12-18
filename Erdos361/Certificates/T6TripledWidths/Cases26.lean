module

public import Erdos361.Certificates.T6TripledWidths.CoreData

/-! # Width repairs at order 26

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The listed secondary supports in block `cases26_0_0`. -/
def cases26_0_0 : List Case := [
  ⟨[1, 10, 11, 12, 13, 23, 24, 25], .dual ⟨[1, 13], false⟩ 1⟩]

/-- Every listed support in `cases26_0_0` passes its width check. -/
theorem cases26_0_0_ok : cases26_0_0.all (caseOK core26_0) = true := by decide +kernel

/-- The listed secondary supports in block `cases26_1_0`. -/
def cases26_1_0 : List Case := [
  ⟨[1, 2, 3, 13, 14, 15, 16, 25], .dual ⟨[1, 3], false⟩ 1⟩]

/-- Every listed support in `cases26_1_0` passes its width check. -/
theorem cases26_1_0_ok : cases26_1_0.all (caseOK core26_1) = true := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
