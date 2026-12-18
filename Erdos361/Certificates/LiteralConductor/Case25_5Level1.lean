module

public import Erdos361.Certificates.LiteralConductor.Case25_5Level0

/-! # Literal conductor certificates at order 25, target 5, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 21 admissible supports of size 1. -/
def supportsCase25_5Level1 : List (List ℕ) := [
  [1],
  [2],
  [3],
  [4],
  [6],
  [7],
  [8],
  [9],
  [11],
  [12],
  [13],
  [14],
  [16],
  [17],
  [18],
  [19],
  [20],
  [21],
  [22],
  [23],
  [24],
]

/-- The 5 orbit certificates at this level. -/
def certsCase25_5Level1 : List Cert := [
  ⟨[20], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [20], 1⟩,
  ], [1]⟩,
  ⟨[21], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [21], 1⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[22], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [22], 1⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[23], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [23], 1⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[24], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [24], 1⟩,
  ], [1, 6, 11, 16, 21]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase25_5Level1 : (certsCase25_5Level1).all (certOK 25 5) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase25_5Level1 : levelOK 25 5 supportsCase25_5Level1 certsCase25_5Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase25_5Level0 : Dense.Kernel.grow 25 5 supportsCase25_5Level0 = supportsCase25_5Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
