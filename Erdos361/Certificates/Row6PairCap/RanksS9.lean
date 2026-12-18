module

public import Erdos361.Certificates.Row6PairCap.BoundedData
public import Erdos361.Certificates.Row6PairCap.LargeData

/-! # Row 6 rank tables at the class `(9/400, 733/1600)` (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 0 pass at the class. -/
theorem indices0S9_ok : indices0.all (indexOK ⟨9, 399⟩ ⟨733, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 1 pass at the class. -/
theorem indices1S9_ok : indices1.all (indexOK ⟨9, 399⟩ ⟨733, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 2 pass at the class. -/
theorem indices2S9_ok : indices2.all (indexOK ⟨9, 399⟩ ⟨733, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 3 pass at the class. -/
theorem indices3S9_ok : indices3.all (indexOK ⟨9, 399⟩ ⟨733, 1599⟩) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The bounded orders of shard 4 pass at the class. -/
theorem indices4S9_ok : indices4.all (indexOK ⟨9, 399⟩ ⟨733, 1599⟩) = true := by
  decide +kernel

/-- All the bounded orders pass at the class. -/
theorem indicesS9_ok : indices.all (indexOK ⟨9, 399⟩ ⟨733, 1599⟩) = true := by
  simp [indices, List.all_append, indices0S9_ok, indices1S9_ok, indices2S9_ok, indices3S9_ok, indices4S9_ok]

/-- The large-order bands pass at the class. -/
theorem rankBandsS9_ok : bandsOK ⟨9, 399⟩ ⟨733, 1599⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
