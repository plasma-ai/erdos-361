module

public import Erdos361.Certificates.T6TripledWidths.CoreData

/-! # Width repairs at order 17

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The listed secondary supports in block `cases17_0_0`. -/
def cases17_0_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[12], .direct⟩,
  ⟨[13], .direct⟩,
  ⟨[14], .direct⟩,
  ⟨[15], .direct⟩,
  ⟨[16], .direct⟩,
  ⟨[12, 13], .direct⟩,
  ⟨[12, 14], .direct⟩,
  ⟨[12, 15], .direct⟩,
  ⟨[12, 16], .direct⟩,
  ⟨[13, 14], .direct⟩,
  ⟨[13, 15], .direct⟩,
  ⟨[13, 16], .direct⟩,
  ⟨[14, 15], .direct⟩,
  ⟨[14, 16], .direct⟩,
  ⟨[15, 16], .direct⟩,
  ⟨[12, 13, 14], .direct⟩,
  ⟨[12, 13, 15], .direct⟩,
  ⟨[12, 13, 16], .direct⟩,
  ⟨[12, 14, 15], .direct⟩,
  ⟨[12, 14, 16], .direct⟩,
  ⟨[12, 15, 16], .direct⟩,
  ⟨[13, 14, 15], .direct⟩,
  ⟨[13, 14, 16], .direct⟩,
  ⟨[13, 15, 16], .direct⟩,
  ⟨[14, 15, 16], .direct⟩,
  ⟨[12, 13, 14, 15], .direct⟩,
  ⟨[12, 13, 14, 16], .direct⟩,
  ⟨[12, 13, 15, 16], .direct⟩,
  ⟨[12, 14, 15, 16], .dual ⟨[12, 16], false⟩ 1⟩,
  ⟨[13, 14, 15, 16], .direct⟩,
  ⟨[12, 13, 14, 15, 16], .dual ⟨[12, 12, 16], false⟩ 1⟩]

/-- Every listed support in `cases17_0_0` passes its width check. -/
theorem cases17_0_0_ok : cases17_0_0.all (caseOK core17_0) = true := by decide +kernel

/-- The listed secondary supports in block `cases17_1_0`. -/
def cases17_1_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[1], .direct⟩,
  ⟨[2], .direct⟩,
  ⟨[3], .direct⟩,
  ⟨[4], .direct⟩,
  ⟨[5], .direct⟩,
  ⟨[1, 2], .direct⟩,
  ⟨[1, 3], .direct⟩,
  ⟨[1, 4], .direct⟩,
  ⟨[1, 5], .direct⟩,
  ⟨[2, 3], .direct⟩,
  ⟨[2, 4], .direct⟩,
  ⟨[2, 5], .direct⟩,
  ⟨[3, 4], .direct⟩,
  ⟨[3, 5], .direct⟩,
  ⟨[4, 5], .direct⟩,
  ⟨[1, 2, 3], .direct⟩,
  ⟨[1, 2, 4], .direct⟩,
  ⟨[1, 2, 5], .direct⟩,
  ⟨[1, 3, 4], .direct⟩,
  ⟨[1, 3, 5], .direct⟩,
  ⟨[1, 4, 5], .direct⟩,
  ⟨[2, 3, 4], .direct⟩,
  ⟨[2, 3, 5], .direct⟩,
  ⟨[2, 4, 5], .direct⟩,
  ⟨[3, 4, 5], .direct⟩,
  ⟨[1, 2, 3, 4], .direct⟩,
  ⟨[1, 2, 3, 5], .dual ⟨[1, 5], false⟩ 1⟩,
  ⟨[1, 2, 4, 5], .direct⟩,
  ⟨[1, 3, 4, 5], .direct⟩,
  ⟨[2, 3, 4, 5], .direct⟩,
  ⟨[1, 2, 3, 4, 5], .dual ⟨[1, 5, 5], false⟩ 1⟩]

/-- Every listed support in `cases17_1_0` passes its width check. -/
theorem cases17_1_0_ok : cases17_1_0.all (caseOK core17_1) = true := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
