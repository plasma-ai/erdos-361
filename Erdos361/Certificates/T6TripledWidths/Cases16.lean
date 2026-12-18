module

public import Erdos361.Certificates.T6TripledWidths.CoreData

/-! # Width repairs at order 16

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The listed secondary supports in block `cases16_0_0`. -/
def cases16_0_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[1], .direct⟩,
  ⟨[7], .direct⟩,
  ⟨[8], .direct⟩,
  ⟨[9], .direct⟩,
  ⟨[15], .direct⟩,
  ⟨[1, 7], .direct⟩,
  ⟨[1, 8], .direct⟩,
  ⟨[1, 9], .direct⟩,
  ⟨[1, 15], .direct⟩,
  ⟨[7, 8], .direct⟩,
  ⟨[7, 9], .direct⟩,
  ⟨[7, 15], .direct⟩,
  ⟨[8, 9], .direct⟩,
  ⟨[8, 15], .direct⟩,
  ⟨[9, 15], .direct⟩,
  ⟨[1, 7, 8], .direct⟩,
  ⟨[1, 7, 9], .direct⟩,
  ⟨[1, 7, 15], .direct⟩,
  ⟨[1, 8, 9], .direct⟩,
  ⟨[1, 8, 15], .direct⟩,
  ⟨[1, 9, 15], .direct⟩,
  ⟨[7, 8, 9], .direct⟩,
  ⟨[7, 8, 15], .direct⟩,
  ⟨[7, 9, 15], .direct⟩,
  ⟨[8, 9, 15], .direct⟩,
  ⟨[1, 7, 8, 9], .direct⟩,
  ⟨[1, 7, 8, 15], .direct⟩,
  ⟨[1, 7, 9, 15], .direct⟩,
  ⟨[1, 8, 9, 15], .direct⟩,
  ⟨[7, 8, 9, 15], .direct⟩,
  ⟨[1, 7, 8, 9, 15], .dual ⟨[7, 7, 15], false⟩ 2⟩]

/-- Every listed support in `cases16_0_0` passes its width check. -/
theorem cases16_0_0_ok : cases16_0_0.all (caseOK core16_0) = true := by decide +kernel

/-- The listed secondary supports in block `cases16_1_0`. -/
def cases16_1_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[1], .direct⟩,
  ⟨[7], .direct⟩,
  ⟨[8], .direct⟩,
  ⟨[9], .direct⟩,
  ⟨[15], .direct⟩,
  ⟨[1, 7], .direct⟩,
  ⟨[1, 8], .direct⟩,
  ⟨[1, 9], .direct⟩,
  ⟨[1, 15], .direct⟩,
  ⟨[7, 8], .direct⟩,
  ⟨[7, 9], .direct⟩,
  ⟨[7, 15], .direct⟩,
  ⟨[8, 9], .direct⟩,
  ⟨[8, 15], .direct⟩,
  ⟨[9, 15], .direct⟩,
  ⟨[1, 7, 8], .direct⟩,
  ⟨[1, 7, 9], .direct⟩,
  ⟨[1, 7, 15], .direct⟩,
  ⟨[1, 8, 9], .direct⟩,
  ⟨[1, 8, 15], .direct⟩,
  ⟨[1, 9, 15], .direct⟩,
  ⟨[7, 8, 9], .direct⟩,
  ⟨[7, 8, 15], .direct⟩,
  ⟨[7, 9, 15], .direct⟩,
  ⟨[8, 9, 15], .direct⟩,
  ⟨[1, 7, 8, 9], .direct⟩,
  ⟨[1, 7, 8, 15], .direct⟩,
  ⟨[1, 7, 9, 15], .direct⟩,
  ⟨[1, 8, 9, 15], .direct⟩,
  ⟨[7, 8, 9, 15], .direct⟩,
  ⟨[1, 7, 8, 9, 15], .dual ⟨[7, 15, 15], false⟩ 2⟩]

/-- Every listed support in `cases16_1_0` passes its width check. -/
theorem cases16_1_0_ok : cases16_1_0.all (caseOK core16_1) = true := by decide +kernel

/-- The listed secondary supports in block `cases16_2_0`. -/
def cases16_2_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[3], .direct⟩,
  ⟨[5], .direct⟩,
  ⟨[8], .direct⟩,
  ⟨[11], .direct⟩,
  ⟨[13], .direct⟩,
  ⟨[3, 5], .direct⟩,
  ⟨[3, 8], .direct⟩,
  ⟨[3, 11], .direct⟩,
  ⟨[3, 13], .direct⟩,
  ⟨[5, 8], .direct⟩,
  ⟨[5, 11], .direct⟩,
  ⟨[5, 13], .direct⟩,
  ⟨[8, 11], .direct⟩,
  ⟨[8, 13], .direct⟩,
  ⟨[11, 13], .direct⟩,
  ⟨[3, 5, 8], .direct⟩,
  ⟨[3, 5, 11], .direct⟩,
  ⟨[3, 5, 13], .direct⟩,
  ⟨[3, 8, 11], .direct⟩,
  ⟨[3, 8, 13], .direct⟩,
  ⟨[3, 11, 13], .direct⟩,
  ⟨[5, 8, 11], .direct⟩,
  ⟨[5, 8, 13], .direct⟩,
  ⟨[5, 11, 13], .direct⟩,
  ⟨[8, 11, 13], .direct⟩,
  ⟨[3, 5, 8, 11], .direct⟩,
  ⟨[3, 5, 8, 13], .direct⟩,
  ⟨[3, 5, 11, 13], .direct⟩,
  ⟨[3, 8, 11, 13], .direct⟩,
  ⟨[5, 8, 11, 13], .direct⟩,
  ⟨[3, 5, 8, 11, 13], .dual ⟨[3, 3, 11], false⟩ 2⟩]

/-- Every listed support in `cases16_2_0` passes its width check. -/
theorem cases16_2_0_ok : cases16_2_0.all (caseOK core16_2) = true := by decide +kernel

/-- The listed secondary supports in block `cases16_4_0`. -/
def cases16_4_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[3], .direct⟩,
  ⟨[5], .direct⟩,
  ⟨[8], .direct⟩,
  ⟨[11], .direct⟩,
  ⟨[13], .direct⟩,
  ⟨[3, 5], .direct⟩,
  ⟨[3, 8], .direct⟩,
  ⟨[3, 11], .direct⟩,
  ⟨[3, 13], .direct⟩,
  ⟨[5, 8], .direct⟩,
  ⟨[5, 11], .direct⟩,
  ⟨[5, 13], .direct⟩,
  ⟨[8, 11], .direct⟩,
  ⟨[8, 13], .direct⟩,
  ⟨[11, 13], .direct⟩,
  ⟨[3, 5, 8], .direct⟩,
  ⟨[3, 5, 11], .direct⟩,
  ⟨[3, 5, 13], .direct⟩,
  ⟨[3, 8, 11], .direct⟩,
  ⟨[3, 8, 13], .direct⟩,
  ⟨[3, 11, 13], .direct⟩,
  ⟨[5, 8, 11], .direct⟩,
  ⟨[5, 8, 13], .direct⟩,
  ⟨[5, 11, 13], .direct⟩,
  ⟨[8, 11, 13], .direct⟩,
  ⟨[3, 5, 8, 11], .direct⟩,
  ⟨[3, 5, 8, 13], .direct⟩,
  ⟨[3, 5, 11, 13], .direct⟩,
  ⟨[3, 8, 11, 13], .direct⟩,
  ⟨[5, 8, 11, 13], .direct⟩,
  ⟨[3, 5, 8, 11, 13], .dual ⟨[3, 11, 11], false⟩ 2⟩]

/-- Every listed support in `cases16_4_0` passes its width check. -/
theorem cases16_4_0_ok : cases16_4_0.all (caseOK core16_4) = true := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
