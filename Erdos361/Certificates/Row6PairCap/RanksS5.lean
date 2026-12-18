module

public import Erdos361.Certificates.Row6PairCap.BoundedData
public import Erdos361.Certificates.Row6PairCap.LargeData

/-! # Row 6 rank tables at the class `(5/378, 1443/3200)` (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 0 pass at the class. -/
theorem indices0S5_ok : indices0.all (indexOK ⟨5, 377⟩ ⟨1443, 3199⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 1 pass at the class. -/
theorem indices1S5_ok : indices1.all (indexOK ⟨5, 377⟩ ⟨1443, 3199⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 2 pass at the class. -/
theorem indices2S5_ok : indices2.all (indexOK ⟨5, 377⟩ ⟨1443, 3199⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 3 pass at the class. -/
theorem indices3S5_ok : indices3.all (indexOK ⟨5, 377⟩ ⟨1443, 3199⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 4 pass at the class. -/
theorem indices4S5_ok : indices4.all (indexOK ⟨5, 377⟩ ⟨1443, 3199⟩) = true := by
  decide +kernel

/-- All the bounded orders pass at the class. -/
theorem indicesS5_ok : indices.all (indexOK ⟨5, 377⟩ ⟨1443, 3199⟩) = true := by
  simp [indices, List.all_append, indices0S5_ok, indices1S5_ok, indices2S5_ok, indices3S5_ok, indices4S5_ok]

/-- The large-order bands pass at the class. -/
theorem rankBandsS5_ok : bandsOK ⟨5, 377⟩ ⟨1443, 3199⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
