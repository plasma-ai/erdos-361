module

public import Erdos361.Certificates.LiteralConductor.Case16_8Level2

/-! # Literal conductor certificates at order 16, target 8, level 3

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 88 admissible supports of size 3. -/
def supportsCase16_8Level3 : List (List ℕ) := [
  [1, 2, 9],
  [1, 2, 10],
  [1, 2, 13],
  [1, 2, 14],
  [1, 2, 15],
  [1, 3, 9],
  [1, 3, 10],
  [1, 3, 11],
  [1, 3, 13],
  [1, 3, 14],
  [1, 3, 15],
  [1, 5, 9],
  [1, 5, 10],
  [1, 5, 11],
  [1, 5, 13],
  [1, 5, 15],
  [1, 9, 10],
  [1, 9, 11],
  [1, 9, 13],
  [1, 10, 11],
  [1, 11, 14],
  [1, 11, 15],
  [1, 13, 15],
  [1, 14, 15],
  [2, 5, 7],
  [2, 5, 9],
  [2, 5, 10],
  [2, 5, 13],
  [2, 5, 15],
  [2, 7, 9],
  [2, 7, 13],
  [2, 7, 14],
  [2, 9, 10],
  [2, 9, 14],
  [2, 10, 13],
  [2, 13, 15],
  [2, 14, 15],
  [3, 6, 7],
  [3, 6, 10],
  [3, 6, 11],
  [3, 6, 13],
  [3, 6, 14],
  [3, 7, 9],
  [3, 7, 11],
  [3, 7, 13],
  [3, 7, 15],
  [3, 9, 10],
  [3, 9, 11],
  [3, 9, 13],
  [3, 9, 14],
  [3, 10, 13],
  [3, 11, 14],
  [3, 11, 15],
  [3, 13, 15],
  [3, 14, 15],
  [5, 6, 7],
  [5, 6, 10],
  [5, 6, 11],
  [5, 6, 15],
  [5, 7, 9],
  [5, 7, 11],
  [5, 7, 13],
  [5, 7, 15],
  [5, 9, 11],
  [5, 9, 13],
  [5, 10, 11],
  [5, 10, 13],
  [5, 11, 15],
  [5, 13, 15],
  [6, 7, 13],
  [6, 7, 14],
  [6, 7, 15],
  [6, 10, 11],
  [6, 10, 13],
  [6, 11, 14],
  [6, 11, 15],
  [6, 13, 15],
  [6, 14, 15],
  [7, 9, 11],
  [7, 9, 13],
  [7, 9, 14],
  [7, 11, 14],
  [7, 11, 15],
  [7, 13, 15],
  [7, 14, 15],
  [9, 10, 11],
  [9, 10, 13],
  [9, 11, 14],
]

/-- The 12 orbit certificates at this level. -/
def certsCase16_8Level3 : List Cert := [
  ⟨[6, 7, 15], 4, [
    ⟨.site, [15], 2⟩,
    ⟨.absent, [7, 7], 1⟩,
    ⟨.reflection, [6, 6, 6, 7, 15], 2⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[6, 10, 13], 36, [
    ⟨.reflection, [6, 6, 6, 6], 6⟩,
    ⟨.absent, [13, 13, 13], 4⟩,
    ⟨.reflection, [10, 10, 10, 13, 13], 12⟩,
    ⟨.target, [6, 6, 6, 6], 3⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[6, 14, 15], 2, [
    ⟨.site, [14], 1⟩,
    ⟨.reflection, [6, 6, 14, 15, 15], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[7, 9, 11], 4, [
    ⟨.reflection, [7, 11, 11, 11], 2⟩,
    ⟨.absent, [7, 7], 1⟩,
    ⟨.site, [9], 4⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[7, 9, 13], 2, [
    ⟨.reflection, [7, 7, 13, 13], 1⟩,
    ⟨.absent, [9, 9], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[7, 9, 14], 2, [
    ⟨.reflection, [7, 7, 14, 14, 14], 1⟩,
    ⟨.absent, [9, 9], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[7, 11, 15], 2, [
    ⟨.reflection, [7, 7, 11, 15], 1⟩,
    ⟨.target, [7, 7, 11, 15], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[7, 13, 15], 2, [
    ⟨.reflection, [7, 7, 13, 13], 1⟩,
    ⟨.site, [15], 2⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[7, 14, 15], 2, [
    ⟨.reflection, [14, 14, 14, 14], 1⟩,
    ⟨.absent, [7, 15], 2⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[9, 10, 11], 2, [
    ⟨.reflection, [9, 9, 11, 11], 1⟩,
    ⟨.site, [10], 2⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[9, 10, 13], 6, [
    ⟨.reflection, [9, 9, 9, 13], 1⟩,
    ⟨.reflection, [10, 10, 10, 13, 13], 2⟩,
    ⟨.target, [9, 9, 9, 13], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[9, 11, 14], 2, [
    ⟨.reflection, [9, 9, 11, 11], 1⟩,
    ⟨.absent, [14, 14], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_8Level3 : (certsCase16_8Level3).all (certOK 16 8) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_8Level3 : levelOK 16 8 supportsCase16_8Level3 certsCase16_8Level3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_8Level2 : Dense.Kernel.grow 16 8 supportsCase16_8Level2 = supportsCase16_8Level3 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
