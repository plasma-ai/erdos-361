module

public import Erdos361.Certificates.LiteralConductor.Case18_6Level0

/-! # Literal conductor certificates at order 18, target 6, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 11 admissible supports of size 1. -/
def supportsCase18_6Level1 : List (List ℕ) := [
  [1],
  [4],
  [5],
  [7],
  [9],
  [10],
  [11],
  [13],
  [15],
  [16],
  [17],
]

/-- The 5 orbit certificates at this level. -/
def certsCase18_6Level1 : List Cert := [
  ⟨[9], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [9], 1⟩,
  ], [1]⟩,
  ⟨[13], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[15], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [15], 1⟩,
  ], [1]⟩,
  ⟨[16], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[17], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [17], 1⟩,
  ], [1, 7, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase18_6Level1 : (certsCase18_6Level1).all (certOK 18 6) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase18_6Level1 : levelOK 18 6 supportsCase18_6Level1 certsCase18_6Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase18_6Level0 : Dense.Kernel.grow 18 6 supportsCase18_6Level0 = supportsCase18_6Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
