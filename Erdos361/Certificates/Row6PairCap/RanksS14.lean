module

public import Erdos361.Certificates.Row6PairCap.BoundedData
public import Erdos361.Certificates.Row6PairCap.LargeData

/-! # Row 6 rank tables at the class `(7/200, 371/800)` (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 0 pass at the class. -/
theorem indices0S14_ok : indices0.all (indexOK ⟨7, 199⟩ ⟨371, 799⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 1 pass at the class. -/
theorem indices1S14_ok : indices1.all (indexOK ⟨7, 199⟩ ⟨371, 799⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 2 pass at the class. -/
theorem indices2S14_ok : indices2.all (indexOK ⟨7, 199⟩ ⟨371, 799⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 3 pass at the class. -/
theorem indices3S14_ok : indices3.all (indexOK ⟨7, 199⟩ ⟨371, 799⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 4 pass at the class. -/
theorem indices4S14_ok : indices4.all (indexOK ⟨7, 199⟩ ⟨371, 799⟩) = true := by
  decide +kernel

/-- All the bounded orders pass at the class. -/
theorem indicesS14_ok : indices.all (indexOK ⟨7, 199⟩ ⟨371, 799⟩) = true := by
  simp [indices, List.all_append, indices0S14_ok, indices1S14_ok, indices2S14_ok, indices3S14_ok, indices4S14_ok]

/-- The large-order bands pass at the class. -/
theorem rankBandsS14_ok : bandsOK ⟨7, 199⟩ ⟨371, 799⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
