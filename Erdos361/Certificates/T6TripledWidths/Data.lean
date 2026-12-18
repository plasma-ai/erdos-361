module

public import Erdos361.Certificates.T6TripledWidths.Proper
public import Erdos361.Certificates.T6TripledWidths.Cases13
public import Erdos361.Certificates.T6TripledWidths.Cases16
public import Erdos361.Certificates.T6TripledWidths.Cases17
public import Erdos361.Certificates.T6TripledWidths.Cases19
public import Erdos361.Certificates.T6TripledWidths.Cases23
public import Erdos361.Certificates.T6TripledWidths.Cases26
public import Erdos361.Certificates.T6TripledWidths.Cases29

/-! # All checked secondary supports of the tripled width tables

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The explicitly checked supports grouped by core and block. -/
def batches : List (Core × List Case) := [
  (core13_0, cases13_0_0),
  (core13_1, cases13_1_0),
  (core13_2, cases13_2_0),
  (core13_3, cases13_3_0),
  (core13_4, cases13_4_0),
  (core16_0, cases16_0_0),
  (core16_1, cases16_1_0),
  (core16_2, cases16_2_0),
  (core16_3, []),
  (core16_4, cases16_4_0),
  (core17_0, cases17_0_0),
  (core17_1, cases17_1_0),
  (core19_0, cases19_0_0),
  (core19_1, cases19_1_0),
  (core19_2, cases19_2_0),
  (core23_0, cases23_0_0),
  (core23_1, cases23_1_0),
  (core23_2, cases23_2_0),
  (core23_3, cases23_3_0),
  (core26_0, cases26_0_0),
  (core26_1, cases26_1_0),
  (core29_0, cases29_0_0),
  (core29_1, cases29_1_0),
  (core29_2, cases29_2_0),
  (core29_3, cases29_3_0)]

/-- Every listed support in every block passes its width check. -/
theorem batches_ok : batches.all (fun b => b.2.all (caseOK b.1)) = true := by
  simp only [batches, List.all_cons, List.all_nil, Bool.and_true,
    cases13_0_0_ok, cases13_1_0_ok, cases13_2_0_ok, cases13_3_0_ok, cases13_4_0_ok, cases16_0_0_ok,
    cases16_1_0_ok, cases16_2_0_ok, cases16_4_0_ok, cases17_0_0_ok, cases17_1_0_ok, cases19_0_0_ok,
    cases19_1_0_ok, cases19_2_0_ok, cases23_0_0_ok, cases23_1_0_ok, cases23_2_0_ok, cases23_3_0_ok,
    cases26_0_0_ok, cases26_1_0_ok, cases29_0_0_ok, cases29_1_0_ok, cases29_2_0_ok, cases29_3_0_ok]

/-- Bounds for all proper subsequences of a core's eligible list. -/
def properBatches : List (Core × ProperCover) := [
  (core16_3, ⟨[3, 7, 8, 11, 12, 15], 3⟩),
  (core23_0, ⟨[16, 17, 18, 19, 20, 21, 22], 16⟩),
  (core23_1, ⟨[1, 17, 18, 19, 20, 21, 22], 1⟩),
  (core23_2, ⟨[1, 2, 3, 4, 5, 6, 22], 22⟩),
  (core23_3, ⟨[1, 2, 3, 4, 5, 6, 7], 5⟩),
  (core26_0, ⟨[1, 10, 11, 12, 13, 23, 24, 25], 1⟩),
  (core26_1, ⟨[1, 2, 3, 13, 14, 15, 16, 25], 3⟩),
  (core29_0, ⟨[20, 21, 22, 23, 24, 25, 26, 27, 28], 22⟩),
  (core29_1, ⟨[1, 2, 3, 23, 24, 25, 26, 27, 28], 3⟩),
  (core29_2, ⟨[1, 2, 3, 4, 5, 6, 26, 27, 28], 5⟩),
  (core29_3, ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9], 7⟩)]

/-- Every listed proper-subset bound passes. -/
theorem proper_batches_ok : properBatches.all (fun b => properOK b.1 b.2) = true := by decide +kernel

/-- Exact count of the explicitly listed supports. -/
theorem explicit_repair_count : (batches.map fun b => b.2.length).sum = 434 := by decide +kernel

end Erdos361.Certificates.T6TripledWidths
