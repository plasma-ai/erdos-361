module

public import Erdos361.Certificates.Ranks.Checker

/-! # Row 10 rank witnesses, orders 7 through 25 -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

/-- The witnesses for orders 7 through 25. -/
def row10Chunk0 : List (List Witness) := [
  -- Order 7.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩],
  -- Order 9.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 2⟩],
  -- Order 11.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 2⟩, ⟨0, 3⟩],
  -- Order 13.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨0, 3⟩],
  -- Order 15.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 2⟩, ⟨1, 3⟩,
   ⟨0, 4⟩],
  -- Order 17.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 1⟩, ⟨2, 2⟩,
   ⟨1, 3⟩, ⟨0, 4⟩],
  -- Order 19.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨3, 2⟩,
   ⟨2, 3⟩, ⟨1, 4⟩, ⟨0, 5⟩],
  -- Order 21.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨4, 1⟩,
   ⟨3, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨0, 5⟩],
  -- Order 23.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩,
   ⟨4, 2⟩, ⟨3, 3⟩, ⟨2, 4⟩, ⟨1, 5⟩, ⟨0, 6⟩],
  -- Order 25.
  [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩,
   ⟨5, 1⟩, ⟨4, 2⟩, ⟨4, 3⟩, ⟨3, 4⟩, ⟨2, 5⟩, ⟨1, 6⟩],
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The witness checks pass throughout this chunk. -/
theorem row10Chunk0_ok : ordersOK row10OK 6 7 row10Chunk0 = true := by
  decide +kernel

end Erdos361.Certificates.Ranks
