module

public import Erdos361.Certificates.Row6PairCap.BoundedData
public import Erdos361.Certificates.Row6PairCap.LargeData

/-! # Row 6 rank tables at the class `(1/100, 717/1600)` (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 0 pass at the class. -/
theorem indices0S3_ok : indices0.all (indexOK ⟨1, 99⟩ ⟨717, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 1 pass at the class. -/
theorem indices1S3_ok : indices1.all (indexOK ⟨1, 99⟩ ⟨717, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 2 pass at the class. -/
theorem indices2S3_ok : indices2.all (indexOK ⟨1, 99⟩ ⟨717, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 3 pass at the class. -/
theorem indices3S3_ok : indices3.all (indexOK ⟨1, 99⟩ ⟨717, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 4 pass at the class. -/
theorem indices4S3_ok : indices4.all (indexOK ⟨1, 99⟩ ⟨717, 1599⟩) = true := by
  decide +kernel

/-- All the bounded orders pass at the class. -/
theorem indicesS3_ok : indices.all (indexOK ⟨1, 99⟩ ⟨717, 1599⟩) = true := by
  simp [indices, List.all_append, indices0S3_ok, indices1S3_ok, indices2S3_ok, indices3S3_ok, indices4S3_ok]

/-- The large-order bands pass at the class. -/
theorem rankBandsS3_ok : bandsOK ⟨1, 99⟩ ⟨717, 1599⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
