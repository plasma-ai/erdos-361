module

public import Erdos361.Certificates.LiteralConductor.Case16_8Level0

/-! # Literal conductor certificates at order 16, target 8, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 12 admissible supports of size 1. -/
def supportsCase16_8Level1 : List (List ℕ) := [
  [1],
  [2],
  [3],
  [5],
  [6],
  [7],
  [9],
  [10],
  [11],
  [13],
  [14],
  [15],
]

/-- The 2 orbit certificates at this level. -/
def certsCase16_8Level1 : List Cert := [
  ⟨[14], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [14], 1⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[15], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [15], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_8Level1 : (certsCase16_8Level1).all (certOK 16 8) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_8Level1 : levelOK 16 8 supportsCase16_8Level1 certsCase16_8Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_8Level0 : Dense.Kernel.grow 16 8 supportsCase16_8Level0 = supportsCase16_8Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
