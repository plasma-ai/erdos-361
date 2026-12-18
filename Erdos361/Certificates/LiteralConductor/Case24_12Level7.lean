module

public import Erdos361.Certificates.LiteralConductor.Case24_12Level6

/-! # Literal conductor certificates at order 24, target 12, level 7

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 36 admissible supports of size 7. -/
def supportsCase24_12Level7 : List (List ℕ) := [
  [1, 2, 3, 13, 14, 15, 16],
  [1, 5, 8, 9, 13, 16, 17],
  [1, 5, 8, 9, 13, 16, 21],
  [1, 5, 8, 9, 13, 17, 21],
  [1, 5, 8, 9, 16, 17, 21],
  [1, 5, 8, 13, 16, 17, 21],
  [1, 5, 9, 13, 16, 17, 21],
  [1, 7, 8, 9, 15, 16, 17],
  [1, 7, 8, 9, 15, 16, 23],
  [1, 7, 8, 9, 15, 17, 23],
  [1, 7, 8, 9, 16, 17, 23],
  [1, 7, 8, 15, 16, 17, 23],
  [1, 7, 9, 15, 16, 17, 23],
  [1, 8, 9, 13, 16, 17, 21],
  [1, 8, 9, 15, 16, 17, 23],
  [2, 7, 9, 14, 16, 19, 21],
  [3, 5, 8, 10, 15, 17, 22],
  [3, 5, 8, 11, 13, 16, 19],
  [3, 5, 8, 11, 13, 16, 21],
  [3, 5, 8, 11, 13, 19, 21],
  [3, 5, 8, 11, 16, 19, 21],
  [3, 5, 8, 13, 16, 19, 21],
  [3, 5, 11, 13, 16, 19, 21],
  [3, 7, 8, 11, 15, 16, 19],
  [3, 7, 8, 11, 15, 16, 23],
  [3, 7, 8, 11, 15, 19, 23],
  [3, 7, 8, 11, 16, 19, 23],
  [3, 7, 8, 15, 16, 19, 23],
  [3, 7, 11, 15, 16, 19, 23],
  [3, 8, 11, 13, 16, 19, 21],
  [3, 8, 11, 15, 16, 19, 23],
  [5, 8, 9, 13, 16, 17, 21],
  [5, 8, 11, 13, 16, 19, 21],
  [7, 8, 9, 15, 16, 17, 23],
  [7, 8, 11, 15, 16, 19, 23],
  [8, 9, 10, 11, 21, 22, 23],
]

/-- The 7 orbit certificates at this level. -/
def certsCase24_12Level7 : List Cert := [
  ⟨[3, 5, 11, 13, 16, 19, 21], 4, [
    ⟨.target, [3, 3, 3, 3], 1⟩,
    ⟨.absent, [5, 5], 2⟩,
    ⟨.reflection, [11, 11, 19, 19], 2⟩,
    ⟨.absent, [13, 13], 2⟩,
    ⟨.site, [16], 4⟩,
    ⟨.absent, [21, 21], 2⟩,
  ], [1, 5, 13, 17]⟩,
  ⟨[3, 7, 11, 15, 16, 19, 23], 4, [
    ⟨.reflection, [7, 7, 23, 23], 2⟩,
    ⟨.target, [3, 3, 3, 3], 1⟩,
    ⟨.target, [11, 11, 16, 23, 23], 2⟩,
    ⟨.target, [15, 15, 15, 15], 1⟩,
    ⟨.target, [16, 16, 19, 19, 19, 19], 1⟩,
  ], [1, 5, 7, 11]⟩,
  ⟨[5, 8, 9, 13, 16, 17, 21], 8, [
    ⟨.reflection, [5, 5, 5, 21], 2⟩,
    ⟨.target, [5, 5, 5, 21], 6⟩,
    ⟨.target, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [9, 16], 4⟩,
    ⟨.reflection, [13, 13, 13, 13, 16, 16], 2⟩,
    ⟨.absent, [8, 17], 8⟩,
  ], [1, 5, 7, 11, 13, 17, 19, 23]⟩,
  ⟨[5, 8, 11, 13, 16, 19, 21], 6, [
    ⟨.reflection, [5, 5, 5, 21], 1⟩,
    ⟨.target, [5, 5, 5, 21], 3⟩,
    ⟨.absent, [11, 16], 6⟩,
    ⟨.reflection, [13, 13, 13, 21], 2⟩,
    ⟨.absent, [8, 19], 6⟩,
  ], [1, 5, 7, 11]⟩,
  ⟨[7, 8, 9, 15, 16, 17, 23], 6, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.absent, [9, 16], 6⟩,
    ⟨.target, [7, 7, 7, 15], 3⟩,
    ⟨.absent, [8, 17], 6⟩,
    ⟨.reflection, [15, 23, 23, 23], 2⟩,
  ], [1, 5, 7, 11, 13, 17, 19, 23]⟩,
  ⟨[7, 8, 11, 15, 16, 19, 23], 2, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.absent, [11, 16], 2⟩,
    ⟨.target, [15, 23, 23, 23], 1⟩,
    ⟨.absent, [8, 19], 2⟩,
  ], [1, 5, 7, 11]⟩,
  ⟨[8, 9, 10, 11, 21, 22, 23], 4, [
    ⟨.reflection, [8, 8, 9, 11], 2⟩,
    ⟨.target, [8, 8, 9, 11], 2⟩,
    ⟨.absent, [10, 22, 23], 4⟩,
    ⟨.target, [21, 21, 21, 21], 1⟩,
  ], [1, 5, 7, 11]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase24_12Level7 : (certsCase24_12Level7).all (certOK 24 12) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase24_12Level7 : levelOK 24 12 supportsCase24_12Level7 certsCase24_12Level7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase24_12Level6 : Dense.Kernel.grow 24 12 supportsCase24_12Level6 = supportsCase24_12Level7 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
