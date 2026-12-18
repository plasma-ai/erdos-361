module

public import Erdos361.Certificates.LiteralConductor.Case27_9Level0

/-! # Literal conductor certificates at order 27, target 9, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 21 admissible supports of size 1. -/
def supportsCase27_9Level1 : List (List ℕ) := [
  [1],
  [2],
  [4],
  [5],
  [6],
  [7],
  [8],
  [10],
  [11],
  [13],
  [14],
  [15],
  [16],
  [17],
  [19],
  [20],
  [22],
  [23],
  [24],
  [25],
  [26],
]

/-- The 3 orbit certificates at this level. -/
def certsCase27_9Level1 : List Cert := [
  ⟨[24], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [24], 1⟩,
  ], [1, 4, 7]⟩,
  ⟨[25], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [25], 1⟩,
  ], [1, 4, 7, 10, 13, 16, 19, 22, 25]⟩,
  ⟨[26], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [26], 1⟩,
  ], [1, 4, 7, 10, 13, 16, 19, 22, 25]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase27_9Level1 : (certsCase27_9Level1).all (certOK 27 9) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase27_9Level1 : levelOK 27 9 supportsCase27_9Level1 certsCase27_9Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase27_9Level0 : Dense.Kernel.grow 27 9 supportsCase27_9Level0 = supportsCase27_9Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
