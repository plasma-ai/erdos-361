module

public import Erdos361.Certificates.LiteralConductor.Case24_12Level7

/-! # Literal conductor certificates at order 24, target 12, level 8

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 4 admissible supports of size 8. -/
def supportsCase24_12Level8 : List (List ℕ) := [
  [1, 5, 8, 9, 13, 16, 17, 21],
  [1, 7, 8, 9, 15, 16, 17, 23],
  [3, 5, 8, 11, 13, 16, 19, 21],
  [3, 7, 8, 11, 15, 16, 19, 23],
]

/-- The 2 orbit certificates at this level. -/
def certsCase24_12Level8 : List Cert := [
  ⟨[3, 5, 8, 11, 13, 16, 19, 21], 4, [
    ⟨.reflection, [5, 5, 13, 13], 2⟩,
    ⟨.target, [11, 11, 11, 11, 16], 1⟩,
    ⟨.site, [16], 3⟩,
    ⟨.target, [3, 3, 3, 8, 19], 4⟩,
    ⟨.target, [21, 21, 21, 21], 1⟩,
  ], [1, 5]⟩,
  ⟨[3, 7, 8, 11, 15, 16, 19, 23], 4, [
    ⟨.site, [16], 2⟩,
    ⟨.target, [7, 7, 23, 23], 2⟩,
    ⟨.reflection, [11, 11, 16, 23, 23], 2⟩,
    ⟨.target, [3, 3, 3, 8, 19], 4⟩,
    ⟨.target, [15, 15, 15, 15], 1⟩,
  ], [1, 7]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase24_12Level8 : (certsCase24_12Level8).all (certOK 24 12) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase24_12Level8 : levelOK 24 12 supportsCase24_12Level8 certsCase24_12Level8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase24_12Level7 : Dense.Kernel.grow 24 12 supportsCase24_12Level7 = supportsCase24_12Level8 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase24_12Level8 : Dense.Kernel.grow 24 12 supportsCase24_12Level8 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
