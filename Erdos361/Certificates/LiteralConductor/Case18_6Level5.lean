module

public import Erdos361.Certificates.LiteralConductor.Case18_6Level4

/-! # Literal conductor certificates at order 18, target 6, level 5

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 3 admissible supports of size 5. -/
def supportsCase18_6Level5 : List (List ℕ) := [
  [1, 9, 10, 11, 17],
  [4, 5, 9, 13, 17],
  [5, 7, 9, 11, 16],
]

/-- The 1 orbit certificates at this level. -/
def certsCase18_6Level5 : List Cert := [
  ⟨[5, 7, 9, 11, 16], 6, [
    ⟨.target, [9, 11, 11, 11], 2⟩,
    ⟨.site, [16], 4⟩,
    ⟨.reflection, [5, 7, 7, 7, 16], 2⟩,
    ⟨.reflection, [5, 5, 5, 9], 1⟩,
    ⟨.target, [5, 5, 5, 9], 3⟩,
  ], [1, 7, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase18_6Level5 : (certsCase18_6Level5).all (certOK 18 6) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase18_6Level5 : levelOK 18 6 supportsCase18_6Level5 certsCase18_6Level5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase18_6Level4 : Dense.Kernel.grow 18 6 supportsCase18_6Level4 = supportsCase18_6Level5 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase18_6Level5 : Dense.Kernel.grow 18 6 supportsCase18_6Level5 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
