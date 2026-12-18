module

public import Erdos361.Certificates.LiteralConductor.Case24_12Level0

/-! # Literal conductor certificates at order 24, target 12, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 18 admissible supports of size 1. -/
def supportsCase24_12Level1 : List (List ℕ) := [
  [1],
  [2],
  [3],
  [5],
  [7],
  [8],
  [9],
  [10],
  [11],
  [13],
  [14],
  [15],
  [16],
  [17],
  [19],
  [21],
  [22],
  [23],
]

/-- The 4 orbit certificates at this level. -/
def certsCase24_12Level1 : List Cert := [
  ⟨[16], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [16], 1⟩,
  ], [1, 5]⟩,
  ⟨[21], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [21], 1⟩,
  ], [1, 5, 7, 11]⟩,
  ⟨[22], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [22], 1⟩,
  ], [1, 5, 7, 11]⟩,
  ⟨[23], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [23], 1⟩,
  ], [1, 5, 7, 11, 13, 17, 19, 23]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase24_12Level1 : (certsCase24_12Level1).all (certOK 24 12) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase24_12Level1 : levelOK 24 12 supportsCase24_12Level1 certsCase24_12Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase24_12Level0 : Dense.Kernel.grow 24 12 supportsCase24_12Level0 = supportsCase24_12Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
