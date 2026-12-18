module

public import Erdos361.Certificates.Row6PairCap.BoundedData
public import Erdos361.Certificates.Row6PairCap.LargeData

/-! # Row 6 rank tables at the class `(0, 37/84)` (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 0 pass at the class. -/
theorem indices0K0_ok : indices0.all (indexOK ⟨0, 0⟩ ⟨37, 83⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 1 pass at the class. -/
theorem indices1K0_ok : indices1.all (indexOK ⟨0, 0⟩ ⟨37, 83⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 2 pass at the class. -/
theorem indices2K0_ok : indices2.all (indexOK ⟨0, 0⟩ ⟨37, 83⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 3 pass at the class. -/
theorem indices3K0_ok : indices3.all (indexOK ⟨0, 0⟩ ⟨37, 83⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 4 pass at the class. -/
theorem indices4K0_ok : indices4.all (indexOK ⟨0, 0⟩ ⟨37, 83⟩) = true := by
  decide +kernel

/-- All the bounded orders pass at the class. -/
theorem indicesK0_ok : indices.all (indexOK ⟨0, 0⟩ ⟨37, 83⟩) = true := by
  simp [indices, List.all_append, indices0K0_ok, indices1K0_ok, indices2K0_ok, indices3K0_ok, indices4K0_ok]

/-- The large-order bands pass at the class. -/
theorem rankBandsK0_ok : bandsOK ⟨0, 0⟩ ⟨37, 83⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
