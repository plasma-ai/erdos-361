module

public import Erdos361.Certificates.T6Dense.Batch

/-!
# A block of 521 dense supports of order 27 and target 9

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- The 74 consecutive pair roots starting at index 106. -/
def deep27_9_6_block : SeedBlock := ⟨106, 74⟩

/-- The nontrivial word duals grouped by support level above the roots. -/
def deep27_9_6_records : List (List Cert) := [
  [],
  [],
  [],
  [],
  [
    ⟨[10, 14, 15, 17, 20, 25], 2, [([10, 14, 14, 25], 1)]⟩,
    ⟨[10, 15, 17, 20, 22, 25], 4, [([10, 20, 20, 20, 20], 1)]⟩,
    ⟨[11, 13, 15, 16, 17, 22], 3, [([11, 11, 11, 13, 17], 1)]⟩,
    ⟨[11, 13, 15, 17, 20, 22], 3, [([11, 11, 11, 13, 17], 1)]⟩,
    ⟨[13, 14, 15, 16, 17, 26], 2, [([13, 16, 17, 17], 1)]⟩,
    ⟨[13, 14, 15, 16, 19, 26], 4, [([13, 26, 26, 26, 26], 1)]⟩,
    ⟨[13, 14, 15, 19, 20, 26], 4, [([13, 26, 26, 26, 26], 1)]⟩,
    ⟨[14, 15, 16, 17, 25, 26], 4, [([14, 14, 14, 14, 17, 17], 1)]⟩]]

set_option maxHeartbeats 500000 in
/-- The sparse kernel checker certifies the entire block. -/
theorem deep27_9_6_ok : sparseBatchOK 27 9 (NQ.ofFrac 103 105)
    (deep27_9_6_block.roots 27 9) deep27_9_6_records = true := by
  decide +kernel

end Erdos361.Certificates.T6Dense
