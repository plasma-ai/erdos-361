module

public import Erdos361.Certificates.LiteralConductor.Case27_3Level0

/-! # Literal conductor certificates at order 27, target 3, level 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 21 admissible supports of size 1. -/
def supportsCase27_3Level1 : List (List ℕ) := [
  [2],
  [4],
  [5],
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
  [20],
  [21],
  [22],
  [23],
  [24],
  [25],
  [26],
]

/-- The 11 orbit certificates at this level. -/
def certsCase27_3Level1 : List Cert := [
  ⟨[6], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [6], 1⟩,
  ], [1]⟩,
  ⟨[9], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [9], 1⟩,
  ], [1]⟩,
  ⟨[12], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [12], 1⟩,
  ], [1]⟩,
  ⟨[18], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [18], 1⟩,
  ], [1]⟩,
  ⟨[20], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [20], 1⟩,
  ], [1, 10, 19]⟩,
  ⟨[21], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [21], 1⟩,
  ], [1]⟩,
  ⟨[22], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [22], 1⟩,
  ], [1, 10, 19]⟩,
  ⟨[23], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [23], 1⟩,
  ], [1, 10, 19]⟩,
  ⟨[24], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [24], 1⟩,
  ], [1]⟩,
  ⟨[25], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [25], 1⟩,
  ], [1, 10, 19]⟩,
  ⟨[26], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.site, [26], 1⟩,
  ], [1, 10, 19]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase27_3Level1 : (certsCase27_3Level1).all (certOK 27 3) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase27_3Level1 : levelOK 27 3 supportsCase27_3Level1 certsCase27_3Level1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase27_3Level0 : Dense.Kernel.grow 27 3 supportsCase27_3Level0 = supportsCase27_3Level1 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
