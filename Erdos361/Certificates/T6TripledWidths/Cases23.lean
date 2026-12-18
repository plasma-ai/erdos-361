module

public import Erdos361.Certificates.T6TripledWidths.CoreData

/-! # Width repairs at order 23

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The listed secondary supports in block `cases23_0_0`. -/
def cases23_0_0 : List Case := [
  ⟨[16, 17, 18, 19, 20, 21, 22], .dual ⟨[16, 16, 22], false⟩ 1⟩]

/-- Every listed support in `cases23_0_0` passes its width check. -/
theorem cases23_0_0_ok : cases23_0_0.all (caseOK core23_0) = true := by decide +kernel

/-- The listed secondary supports in block `cases23_1_0`. -/
def cases23_1_0 : List Case := [
  ⟨[1, 17, 18, 19, 20, 21, 22], .dual ⟨[17, 22], false⟩ 1⟩]

/-- Every listed support in `cases23_1_0` passes its width check. -/
theorem cases23_1_0_ok : cases23_1_0.all (caseOK core23_1) = true := by decide +kernel

/-- The listed secondary supports in block `cases23_2_0`. -/
def cases23_2_0 : List Case := [
  ⟨[1, 2, 3, 4, 5, 6, 22], .dual ⟨[1, 6], false⟩ 1⟩]

/-- Every listed support in `cases23_2_0` passes its width check. -/
theorem cases23_2_0_ok : cases23_2_0.all (caseOK core23_2) = true := by decide +kernel

/-- The listed secondary supports in block `cases23_3_0`. -/
def cases23_3_0 : List Case := [
  ⟨[1, 2, 3, 4, 5, 6, 7], .dual ⟨[1, 7, 7], false⟩ 1⟩]

/-- Every listed support in `cases23_3_0` passes its width check. -/
theorem cases23_3_0_ok : cases23_3_0.all (caseOK core23_3) = true := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
