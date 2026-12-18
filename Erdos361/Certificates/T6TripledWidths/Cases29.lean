module

public import Erdos361.Certificates.T6TripledWidths.CoreData

/-! # Width repairs at order 29

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The listed secondary supports in block `cases29_0_0`. -/
def cases29_0_0 : List Case := [
  ⟨[20, 21, 22, 23, 24, 25, 26, 27, 28], .dual ⟨[20, 26], false⟩ 1⟩]

/-- Every listed support in `cases29_0_0` passes its width check. -/
theorem cases29_0_0_ok : cases29_0_0.all (caseOK core29_0) = true := by decide +kernel

/-- The listed secondary supports in block `cases29_1_0`. -/
def cases29_1_0 : List Case := [
  ⟨[1, 2, 3, 23, 24, 25, 26, 27, 28], .dual ⟨[1, 3], false⟩ 1⟩]

/-- Every listed support in `cases29_1_0` passes its width check. -/
theorem cases29_1_0_ok : cases29_1_0.all (caseOK core29_1) = true := by decide +kernel

/-- The listed secondary supports in block `cases29_2_0`. -/
def cases29_2_0 : List Case := [
  ⟨[1, 2, 3, 4, 5, 6, 26, 27, 28], .dual ⟨[1, 6], false⟩ 1⟩]

/-- Every listed support in `cases29_2_0` passes its width check. -/
theorem cases29_2_0_ok : cases29_2_0.all (caseOK core29_2) = true := by decide +kernel

/-- The listed secondary supports in block `cases29_3_0`. -/
def cases29_3_0 : List Case := [
  ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9], .dual ⟨[1, 9], false⟩ 1⟩]

/-- Every listed support in `cases29_3_0` passes its width check. -/
theorem cases29_3_0_ok : cases29_3_0.all (caseOK core29_3) = true := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
