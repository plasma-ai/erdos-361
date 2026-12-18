module

public import Erdos361.Certificates.T6TripledWidths.CoreData

/-! # Width repairs at order 13

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The listed secondary supports in block `cases13_0_0`. -/
def cases13_0_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[2], .direct⟩,
  ⟨[4], .direct⟩,
  ⟨[9], .direct⟩,
  ⟨[11], .direct⟩,
  ⟨[2, 4], .direct⟩,
  ⟨[2, 9], .direct⟩,
  ⟨[2, 11], .direct⟩,
  ⟨[4, 9], .direct⟩,
  ⟨[4, 11], .direct⟩,
  ⟨[9, 11], .direct⟩,
  ⟨[2, 4, 9], .direct⟩,
  ⟨[2, 4, 11], .direct⟩,
  ⟨[2, 9, 11], .direct⟩,
  ⟨[4, 9, 11], .direct⟩,
  ⟨[2, 4, 9, 11], .dual ⟨[2, 4, 4], false⟩ 2⟩]

/-- Every listed support in `cases13_0_0` passes its width check. -/
theorem cases13_0_0_ok : cases13_0_0.all (caseOK core13_0) = true := by decide +kernel

/-- The listed secondary supports in block `cases13_1_0`. -/
def cases13_1_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[3], .direct⟩,
  ⟨[6], .direct⟩,
  ⟨[9], .direct⟩,
  ⟨[10], .direct⟩,
  ⟨[3, 6], .direct⟩,
  ⟨[3, 9], .direct⟩,
  ⟨[3, 10], .direct⟩,
  ⟨[6, 9], .direct⟩,
  ⟨[6, 10], .direct⟩,
  ⟨[9, 10], .direct⟩,
  ⟨[3, 6, 9], .direct⟩,
  ⟨[3, 6, 10], .direct⟩,
  ⟨[3, 9, 10], .direct⟩,
  ⟨[6, 9, 10], .direct⟩,
  ⟨[3, 6, 9, 10], .dual ⟨[3, 9, 9], false⟩ 1⟩]

/-- Every listed support in `cases13_1_0` passes its width check. -/
theorem cases13_1_0_ok : cases13_1_0.all (caseOK core13_1) = true := by decide +kernel

/-- The listed secondary supports in block `cases13_2_0`. -/
def cases13_2_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[4], .direct⟩,
  ⟨[8], .direct⟩,
  ⟨[9], .direct⟩,
  ⟨[12], .direct⟩,
  ⟨[4, 8], .direct⟩,
  ⟨[4, 9], .direct⟩,
  ⟨[4, 12], .direct⟩,
  ⟨[8, 9], .direct⟩,
  ⟨[8, 12], .direct⟩,
  ⟨[9, 12], .direct⟩,
  ⟨[4, 8, 9], .direct⟩,
  ⟨[4, 8, 12], .direct⟩,
  ⟨[4, 9, 12], .direct⟩,
  ⟨[8, 9, 12], .direct⟩,
  ⟨[4, 8, 9, 12], .dual ⟨[4, 12], false⟩ 1⟩]

/-- Every listed support in `cases13_2_0` passes its width check. -/
theorem cases13_2_0_ok : cases13_2_0.all (caseOK core13_2) = true := by decide +kernel

/-- The listed secondary supports in block `cases13_3_0`. -/
def cases13_3_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[6], .direct⟩,
  ⟨[11], .direct⟩,
  ⟨[12], .direct⟩,
  ⟨[6, 11], .direct⟩,
  ⟨[6, 12], .direct⟩,
  ⟨[11, 12], .direct⟩,
  ⟨[6, 11, 12], .dual ⟨[6, 11], false⟩ 1⟩]

/-- Every listed support in `cases13_3_0` passes its width check. -/
theorem cases13_3_0_ok : cases13_3_0.all (caseOK core13_3) = true := by decide +kernel

/-- The listed secondary supports in block `cases13_4_0`. -/
def cases13_4_0 : List Case := [
  ⟨[], .direct⟩,
  ⟨[9], .direct⟩,
  ⟨[10], .direct⟩,
  ⟨[11], .direct⟩,
  ⟨[12], .direct⟩,
  ⟨[9, 10], .direct⟩,
  ⟨[9, 11], .direct⟩,
  ⟨[9, 12], .direct⟩,
  ⟨[10, 11], .direct⟩,
  ⟨[10, 12], .direct⟩,
  ⟨[11, 12], .direct⟩,
  ⟨[9, 10, 11], .direct⟩,
  ⟨[9, 10, 12], .direct⟩,
  ⟨[9, 11, 12], .dual ⟨[9, 9, 9], true⟩ 2⟩,
  ⟨[10, 11, 12], .direct⟩,
  ⟨[9, 10, 11, 12], .dual ⟨[9, 9, 9], true⟩ 2⟩]

/-- Every listed support in `cases13_4_0` passes its width check. -/
theorem cases13_4_0_ok : cases13_4_0.all (caseOK core13_4) = true := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
