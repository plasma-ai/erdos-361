module

public import Erdos361.Certificates.T7Ceilings.Checker

/-!
# Supports of index 8

The 64 supports of the zero-label ceiling at index 8, target 4 and
ceiling 7/20: 64 with dual certificates and 0 with rejecting words.
`decide +kernel` checks them.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Ceilings

/-- The supports of index 8, in the order of the sublists of the allowed labels. -/
def supports8 : List Branch := [
    .dual [] 1 [⟨.pack, [0], 1⟩],
    .dual [1] 4 [⟨.pack, [0], 3⟩, ⟨.zero, [1, 1, 1, 1], 1⟩],
    .dual [2] 2 [⟨.pack, [0], 1⟩, ⟨.zero, [2, 2], 1⟩],
    .dual [1, 2] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [1, 1, 2], 2⟩],
    .dual [3] 4 [⟨.pack, [0], 3⟩, ⟨.zero, [3, 3, 3, 3], 1⟩],
    .dual [1, 3] 1 [⟨.zero, [1, 3], 1⟩],
    .dual [2, 3] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [2, 2], 2⟩, ⟨.zero, [3, 3, 3, 3], 1⟩],
    .dual [1, 2, 3] 2 [⟨.tail, [1, 3], 1⟩, ⟨.zero, [1, 3], 1⟩, ⟨.zero, [2, 2], 1⟩],
    .dual [5] 4 [⟨.pack, [0], 3⟩, ⟨.zero, [5, 5, 5, 5], 1⟩],
    .dual [1, 5] 2 [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 5, 5], 1⟩],
    .dual [2, 5] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [2, 5, 5], 2⟩],
    .dual [1, 2, 5] 2 [⟨.zero, [1, 1, 2], 1⟩, ⟨.zero, [2, 5, 5], 1⟩],
    .dual [3, 5] 4 [⟨.pack, [0], 2⟩, ⟨.zero, [3, 3, 3, 3], 1⟩, ⟨.zero, [5, 5, 5, 5], 1⟩],
    .dual [1, 3, 5] 4 [⟨.tail, [1, 3], 1⟩, ⟨.zero, [1, 3], 3⟩, ⟨.zero, [5, 5, 5, 5], 1⟩],
    .dual [2, 3, 5] 4 [⟨.zero, [2, 2], 1⟩, ⟨.zero, [2, 5, 5], 2⟩, ⟨.zero, [3, 3, 3, 3], 1⟩],
    .dual [1, 2, 3, 5] 4
      [⟨.tail, [1, 3], 3⟩, ⟨.zero, [1, 3], 1⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [2, 5, 5], 2⟩],
    .dual [6] 2 [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [1, 6] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1, 1], 1⟩],
    .dual [2, 6] 2 [⟨.zero, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [1, 2, 6] 4 [⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 2], 2⟩],
    .dual [3, 6] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [3, 3, 6], 2⟩],
    .dual [1, 3, 6] 2 [⟨.tail, [1, 3], 1⟩, ⟨.zero, [1, 3], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [2, 3, 6] 4
      [⟨.tail, [2, 2], 1⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [3, 3, 6], 2⟩],
    .dual [1, 2, 3, 6] 2 [⟨.tail, [1, 3], 2⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [5, 6] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [5, 5, 5, 5], 1⟩],
    .dual [1, 5, 6] 1 [⟨.zero, [1, 5, 6], 1⟩],
    .dual [2, 5, 6] 4 [⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [2, 5, 5], 2⟩],
    .dual [1, 2, 5, 6] 2 [⟨.tail, [6, 6], 1⟩, ⟨.zero, [1, 1, 2], 1⟩, ⟨.zero, [2, 5, 5], 1⟩],
    .dual [3, 5, 6] 4 [⟨.zero, [6, 6], 1⟩, ⟨.zero, [3, 3, 6], 2⟩, ⟨.zero, [5, 5, 5, 5], 1⟩],
    .dual [1, 3, 5, 6] 4
      [⟨.tail, [1, 3], 3⟩, ⟨.zero, [1, 3], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [5, 5, 5, 5], 1⟩],
    .dual [2, 3, 5, 6] 4
      [⟨.tail, [2, 2], 1⟩, ⟨.tail, [6, 6], 1⟩, ⟨.zero, [2, 5, 5], 2⟩, ⟨.zero, [3, 3, 6], 2⟩],
    .dual [1, 2, 3, 5, 6] 4
      [⟨.tail, [1, 3], 4⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [2, 5, 5], 2⟩],
    .dual [7] 4 [⟨.pack, [0], 3⟩, ⟨.zero, [7, 7, 7, 7], 1⟩],
    .dual [1, 7] 4 [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1, 1], 1⟩, ⟨.zero, [7, 7, 7, 7], 1⟩],
    .dual [2, 7] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [2, 2], 2⟩, ⟨.zero, [7, 7, 7, 7], 1⟩],
    .dual [1, 2, 7] 4 [⟨.zero, [2, 2], 1⟩, ⟨.zero, [1, 1, 2], 2⟩, ⟨.zero, [7, 7, 7, 7], 1⟩],
    .dual [3, 7] 2 [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3, 7, 7], 1⟩],
    .dual [1, 3, 7] 4 [⟨.tail, [1, 3], 1⟩, ⟨.zero, [1, 3], 3⟩, ⟨.zero, [7, 7, 7, 7], 1⟩],
    .dual [2, 3, 7] 1 [⟨.zero, [2, 3, 7], 1⟩],
    .dual [1, 2, 3, 7] 4
      [⟨.tail, [1, 3], 3⟩, ⟨.zero, [1, 3], 1⟩, ⟨.zero, [2, 2], 2⟩, ⟨.zero, [7, 7, 7, 7], 1⟩],
    .dual [5, 7] 1 [⟨.zero, [5, 7], 1⟩],
    .dual [1, 5, 7] 4 [⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 3⟩, ⟨.zero, [1, 1, 1, 1], 1⟩],
    .dual [2, 5, 7] 2 [⟨.tail, [2, 2], 1⟩, ⟨.zero, [5, 7], 2⟩],
    .dual [1, 2, 5, 7] 4
      [⟨.tail, [2, 2], 1⟩, ⟨.tail, [5, 7], 2⟩, ⟨.zero, [5, 7], 2⟩, ⟨.zero, [1, 1, 2], 2⟩],
    .dual [3, 5, 7] 4 [⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 3⟩, ⟨.zero, [3, 3, 3, 3], 1⟩],
    .dual [1, 3, 5, 7] 1 [⟨.tail, [1, 3], 1⟩, ⟨.zero, [5, 7], 1⟩],
    .dual [2, 3, 5, 7] 4
      [⟨.tail, [2, 2], 2⟩, ⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 3⟩, ⟨.zero, [3, 3, 3, 3], 1⟩],
    .dual [1, 2, 3, 5, 7] 2 [⟨.tail, [1, 3], 2⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [5, 7], 2⟩],
    .dual [6, 7] 4 [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [6, 7, 7], 2⟩],
    .dual [1, 6, 7] 4 [⟨.zero, [6, 6], 1⟩, ⟨.zero, [6, 7, 7], 2⟩, ⟨.zero, [1, 1, 1, 1], 1⟩],
    .dual [2, 6, 7] 4
      [⟨.tail, [2, 2], 1⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [6, 7, 7], 2⟩],
    .dual [1, 2, 6, 7] 4
      [⟨.tail, [2, 2], 1⟩, ⟨.tail, [6, 6], 1⟩, ⟨.zero, [1, 1, 2], 2⟩, ⟨.zero, [6, 7, 7], 2⟩],
    .dual [3, 6, 7] 2 [⟨.zero, [3, 3, 6], 1⟩, ⟨.zero, [6, 7, 7], 1⟩],
    .dual [1, 3, 6, 7] 4
      [⟨.tail, [1, 3], 3⟩, ⟨.zero, [1, 3], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [6, 7, 7], 2⟩],
    .dual [2, 3, 6, 7] 2 [⟨.tail, [6, 6], 1⟩, ⟨.zero, [2, 3, 7], 2⟩],
    .dual [1, 2, 3, 6, 7] 4
      [⟨.tail, [1, 3], 4⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩,
      ⟨.zero, [6, 7, 7], 2⟩],
    .dual [5, 6, 7] 2 [⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [1, 5, 6, 7] 4
      [⟨.tail, [5, 7], 3⟩, ⟨.zero, [5, 7], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1, 1], 1⟩],
    .dual [2, 5, 6, 7] 2
      [⟨.tail, [2, 2], 1⟩, ⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [1, 2, 5, 6, 7] 4
      [⟨.tail, [2, 2], 1⟩, ⟨.tail, [5, 7], 4⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 2], 2⟩],
    .dual [3, 5, 6, 7] 4
      [⟨.tail, [5, 7], 3⟩, ⟨.zero, [5, 7], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [3, 3, 6], 2⟩],
    .dual [1, 3, 5, 6, 7] 2
      [⟨.tail, [1, 3], 2⟩, ⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 1⟩, ⟨.zero, [6, 6], 1⟩],
    .dual [2, 3, 5, 6, 7] 4
      [⟨.tail, [2, 2], 2⟩, ⟨.tail, [5, 7], 3⟩, ⟨.zero, [5, 7], 1⟩, ⟨.zero, [6, 6], 1⟩,
      ⟨.zero, [3, 3, 6], 2⟩],
    .dual [1, 2, 3, 5, 6, 7] 2
      [⟨.tail, [1, 3], 2⟩, ⟨.tail, [2, 2], 1⟩, ⟨.tail, [5, 7], 1⟩, ⟨.zero, [5, 7], 1⟩,
      ⟨.zero, [6, 6], 1⟩]]

/-- Every support of index 8 passes. -/
theorem supports8_ok : indexOK 8 4 42 supports8 = true := by decide +kernel

end Erdos361.Certificates.T7Ceilings
