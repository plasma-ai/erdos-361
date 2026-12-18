module

public import Erdos361.Certificates.LiteralConductor.Case16_4Level4

/-! # Literal conductor certificates at order 16, target 4, level 5

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 4 admissible supports of size 5. -/
def supportsCase16_4Level5 : List (List ℕ) := [
  [1, 5, 8, 9, 13],
  [1, 7, 8, 9, 15],
  [3, 5, 8, 11, 13],
  [3, 7, 8, 11, 15],
]

/-- The 3 orbit certificates at this level. -/
def certsCase16_4Level5 : List Cert := [
  ⟨[1, 5, 8, 9, 13], 4, [
    ⟨.reflection, [5, 5, 13, 13], 2⟩,
    ⟨.target, [1, 1, 1, 1], 1⟩,
    ⟨.target, [9, 9, 9, 9], 1⟩,
    ⟨.site, [8], 4⟩,
  ], [1]⟩,
  ⟨[3, 5, 8, 11, 13], 4, [
    ⟨.reflection, [3, 3, 3, 11], 1⟩,
    ⟨.target, [5, 5, 8, 8, 13, 13], 2⟩,
    ⟨.reflection, [3, 11, 11, 11], 1⟩,
  ], [1, 5]⟩,
  ⟨[3, 7, 8, 11, 15], 6, [
    ⟨.target, [3, 3, 3, 11], 2⟩,
    ⟨.reflection, [7, 7, 8, 15, 15], 3⟩,
    ⟨.target, [8, 11, 11, 11, 11], 1⟩,
    ⟨.site, [8], 2⟩,
  ], [1]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_4Level5 : (certsCase16_4Level5).all (certOK 16 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_4Level5 : levelOK 16 4 supportsCase16_4Level5 certsCase16_4Level5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_4Level4 : Dense.Kernel.grow 16 4 supportsCase16_4Level4 = supportsCase16_4Level5 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase16_4Level5 : Dense.Kernel.grow 16 4 supportsCase16_4Level5 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
