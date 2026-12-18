module

public import Erdos361.Certificates.LiteralConductor.Case16_4Level2

/-! # Literal conductor certificates at order 16, target 4, level 3

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 72 admissible supports of size 3. -/
def supportsCase16_4Level3 : List (List ℕ) := [
  [1, 5, 6],
  [1, 5, 7],
  [1, 5, 8],
  [1, 5, 9],
  [1, 5, 11],
  [1, 5, 13],
  [1, 6, 9],
  [1, 6, 11],
  [1, 7, 8],
  [1, 7, 9],
  [1, 7, 11],
  [1, 7, 14],
  [1, 7, 15],
  [1, 8, 9],
  [1, 8, 13],
  [1, 8, 15],
  [1, 9, 13],
  [1, 9, 14],
  [1, 9, 15],
  [1, 11, 13],
  [1, 11, 15],
  [1, 13, 14],
  [1, 13, 15],
  [1, 14, 15],
  [3, 5, 6],
  [3, 5, 7],
  [3, 5, 8],
  [3, 5, 9],
  [3, 5, 11],
  [3, 5, 13],
  [3, 6, 9],
  [3, 6, 13],
  [3, 7, 8],
  [3, 7, 9],
  [3, 7, 11],
  [3, 7, 15],
  [3, 8, 11],
  [3, 8, 13],
  [3, 8, 15],
  [3, 9, 13],
  [3, 9, 15],
  [3, 11, 13],
  [3, 11, 15],
  [3, 13, 15],
  [5, 6, 11],
  [5, 6, 13],
  [5, 7, 9],
  [5, 7, 11],
  [5, 7, 14],
  [5, 8, 9],
  [5, 8, 11],
  [5, 8, 13],
  [5, 9, 13],
  [5, 9, 14],
  [5, 11, 13],
  [5, 13, 14],
  [6, 9, 13],
  [6, 11, 13],
  [7, 8, 9],
  [7, 8, 11],
  [7, 8, 15],
  [7, 9, 14],
  [7, 9, 15],
  [7, 11, 15],
  [8, 9, 13],
  [8, 9, 15],
  [8, 11, 13],
  [8, 11, 15],
  [9, 13, 15],
  [9, 14, 15],
  [11, 13, 15],
  [13, 14, 15],
]

/-- The 20 orbit certificates at this level. -/
def certsCase16_4Level3 : List Cert := [
  ⟨[5, 6, 13], 6, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.site, [13], 4⟩,
    ⟨.reflection, [5, 6, 6, 6, 13], 2⟩,
  ], [1, 5]⟩,
  ⟨[5, 7, 9], 4, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [7, 7], 2⟩,
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 7, 11], 2, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [7, 7], 1⟩,
    ⟨.absent, [11, 11], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 8, 13], 2, [
    ⟨.target, [5, 5, 5, 8, 13], 1⟩,
    ⟨.reflection, [5, 5, 5, 8, 13], 1⟩,
  ], [1, 5]⟩,
  ⟨[5, 9, 13], 2, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [9, 13], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 11, 13], 2, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [11, 13], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 13, 14], 2, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [13, 14], 2⟩,
  ], [1, 5]⟩,
  ⟨[6, 9, 13], 6, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.reflection, [6, 6, 6, 9, 9], 2⟩,
    ⟨.absent, [13, 13], 3⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 8, 9], 4, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.reflection, [7, 7, 7, 7, 8], 1⟩,
    ⟨.site, [8], 3⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 8, 15], 2, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.site, [8], 2⟩,
    ⟨.target, [7, 7, 7, 15], 1⟩,
  ], [1, 5]⟩,
  ⟨[7, 9, 14], 2, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [7, 14], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 9, 15], 4, [
    ⟨.reflection, [7, 7, 7, 15], 2⟩,
    ⟨.absent, [9, 9], 1⟩,
    ⟨.absent, [9, 15], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 11, 15], 2, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.site, [11], 1⟩,
    ⟨.absent, [11, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[8, 9, 13], 2, [
    ⟨.site, [8], 1⟩,
    ⟨.reflection, [8, 9, 9, 13, 13], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[8, 11, 13], 4, [
    ⟨.reflection, [13, 13, 13, 13], 1⟩,
    ⟨.site, [8], 3⟩,
    ⟨.reflection, [8, 11, 11, 11, 11], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[8, 11, 15], 2, [
    ⟨.reflection, [11, 11, 15, 15], 1⟩,
    ⟨.site, [8], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[9, 13, 15], 2, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [13, 13], 1⟩,
    ⟨.absent, [15, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[9, 14, 15], 6, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [14, 14], 2⟩,
    ⟨.reflection, [9, 14, 15, 15, 15], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[11, 13, 15], 2, [
    ⟨.reflection, [11, 11, 15, 15], 1⟩,
    ⟨.site, [13], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[13, 14, 15], 4, [
    ⟨.site, [14], 1⟩,
    ⟨.reflection, [13, 13, 13, 14, 15], 2⟩,
    ⟨.absent, [14, 15, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_4Level3 : (certsCase16_4Level3).all (certOK 16 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_4Level3 : levelOK 16 4 supportsCase16_4Level3 certsCase16_4Level3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_4Level2 : Dense.Kernel.grow 16 4 supportsCase16_4Level2 = supportsCase16_4Level3 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
