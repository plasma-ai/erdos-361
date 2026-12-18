module

public import Erdos361.Certificates.LiteralConductor.Case16_4Level0

/-! # Literal conductor certificates at order 16, target 4, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 11 admissible supports of size 1. -/
def supportsCase16_4Level1 : List (List ℕ) := [
  [1],
  [3],
  [5],
  [6],
  [7],
  [8],
  [9],
  [11],
  [13],
  [14],
  [15],
]

/-- The 4 orbit certificates at this level. -/
def certsCase16_4Level1 : List Cert := [
  ⟨[8], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [8], 1⟩,
  ], [1]⟩,
  ⟨[13], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [13], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[14], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [14], 1⟩,
  ], [1, 5]⟩,
  ⟨[15], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [15], 1⟩,
  ], [1, 5, 9, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_4Level1 : (certsCase16_4Level1).all (certOK 16 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_4Level1 : levelOK 16 4 supportsCase16_4Level1 certsCase16_4Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_4Level0 : Dense.Kernel.grow 16 4 supportsCase16_4Level0 = supportsCase16_4Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
