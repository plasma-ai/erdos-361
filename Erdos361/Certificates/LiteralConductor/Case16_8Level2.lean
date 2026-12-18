module

public import Erdos361.Certificates.LiteralConductor.Case16_8Level1

/-! # Literal conductor certificates at order 16, target 8, level 2

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 52 admissible supports of size 2. -/
def supportsCase16_8Level2 : List (List ℕ) := [
  [1, 2],
  [1, 3],
  [1, 5],
  [1, 9],
  [1, 10],
  [1, 11],
  [1, 13],
  [1, 14],
  [1, 15],
  [2, 5],
  [2, 7],
  [2, 9],
  [2, 10],
  [2, 13],
  [2, 14],
  [2, 15],
  [3, 6],
  [3, 7],
  [3, 9],
  [3, 10],
  [3, 11],
  [3, 13],
  [3, 14],
  [3, 15],
  [5, 6],
  [5, 7],
  [5, 9],
  [5, 10],
  [5, 11],
  [5, 13],
  [5, 15],
  [6, 7],
  [6, 10],
  [6, 11],
  [6, 13],
  [6, 14],
  [6, 15],
  [7, 9],
  [7, 11],
  [7, 13],
  [7, 14],
  [7, 15],
  [9, 10],
  [9, 11],
  [9, 13],
  [9, 14],
  [10, 11],
  [10, 13],
  [11, 14],
  [11, 15],
  [13, 15],
  [14, 15],
]

/-- The 9 orbit certificates at this level. -/
def certsCase16_8Level2 : List Cert := [
  ⟨[6, 10], 2, [
    ⟨.reflection, [6, 6, 6, 6], 1⟩,
    ⟨.absent, [10, 10], 1⟩,
  ], [1, 3]⟩,
  ⟨[6, 14], 2, [
    ⟨.reflection, [6, 6, 6, 6], 1⟩,
    ⟨.site, [14], 2⟩,
  ], [1, 3]⟩,
  ⟨[7, 9], 2, [
    ⟨.site, [0], 2⟩,
    ⟨.absent, [7, 7], 1⟩,
    ⟨.absent, [9, 9], 1⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[7, 15], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.absent, [7, 15], 1⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[10, 11], 2, [
    ⟨.reflection, [10, 10, 10, 10], 1⟩,
    ⟨.absent, [11, 11], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[11, 14], 2, [
    ⟨.reflection, [14, 14, 14, 14], 1⟩,
    ⟨.absent, [11, 11], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[11, 15], 4, [
    ⟨.reflection, [11, 15, 15, 15], 2⟩,
    ⟨.absent, [11, 11], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[13, 15], 2, [
    ⟨.reflection, [13, 13, 15, 15], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[14, 15], 2, [
    ⟨.reflection, [14, 14, 14, 15, 15], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_8Level2 : (certsCase16_8Level2).all (certOK 16 8) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_8Level2 : levelOK 16 8 supportsCase16_8Level2 certsCase16_8Level2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_8Level1 : Dense.Kernel.grow 16 8 supportsCase16_8Level1 = supportsCase16_8Level2 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
