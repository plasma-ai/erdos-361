module

public import Erdos361.Certificates.LiteralConductor.Case16_4Level1

/-! # Literal conductor certificates at order 16, target 4, level 2

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 44 admissible supports of size 2. -/
def supportsCase16_4Level2 : List (List ℕ) := [
  [1, 5],
  [1, 6],
  [1, 7],
  [1, 8],
  [1, 9],
  [1, 11],
  [1, 13],
  [1, 14],
  [1, 15],
  [3, 5],
  [3, 6],
  [3, 7],
  [3, 8],
  [3, 9],
  [3, 11],
  [3, 13],
  [3, 15],
  [5, 6],
  [5, 7],
  [5, 8],
  [5, 9],
  [5, 11],
  [5, 13],
  [5, 14],
  [6, 9],
  [6, 11],
  [6, 13],
  [7, 8],
  [7, 9],
  [7, 11],
  [7, 14],
  [7, 15],
  [8, 9],
  [8, 11],
  [8, 13],
  [8, 15],
  [9, 13],
  [9, 14],
  [9, 15],
  [11, 13],
  [11, 15],
  [13, 14],
  [13, 15],
  [14, 15],
]

/-- The 12 orbit certificates at this level. -/
def certsCase16_4Level2 : List Cert := [
  ⟨[5, 13], 2, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.site, [13], 2⟩,
  ], [1, 5]⟩,
  ⟨[7, 9], 2, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [7, 7], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 15], 2, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.target, [7, 7, 7, 15], 1⟩,
  ], [1, 5]⟩,
  ⟨[8, 13], 2, [
    ⟨.reflection, [13, 13, 13, 13], 1⟩,
    ⟨.site, [8], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[8, 15], 2, [
    ⟨.site, [8], 1⟩,
    ⟨.reflection, [8, 15, 15, 15, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[9, 13], 2, [
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [13, 13], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[9, 14], 6, [
    ⟨.reflection, [9, 9, 9, 9], 2⟩,
    ⟨.reflection, [14, 14, 14, 14, 14, 14], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[11, 13], 10, [
    ⟨.reflection, [13, 13, 13, 13], 3⟩,
    ⟨.reflection, [11, 11, 11, 11, 11, 13], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[11, 15], 2, [
    ⟨.reflection, [11, 11, 15, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[13, 14], 6, [
    ⟨.reflection, [13, 13, 13, 13], 1⟩,
    ⟨.reflection, [13, 13, 14, 14, 14], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[13, 15], 2, [
    ⟨.reflection, [13, 13, 13, 13], 1⟩,
    ⟨.absent, [15, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[14, 15], 6, [
    ⟨.site, [0], 4⟩,
    ⟨.reflection, [14, 14, 14, 14, 14, 14], 1⟩,
    ⟨.absent, [15, 15, 15], 2⟩,
  ], [1, 5, 9, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_4Level2 : (certsCase16_4Level2).all (certOK 16 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_4Level2 : levelOK 16 4 supportsCase16_4Level2 certsCase16_4Level2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_4Level1 : Dense.Kernel.grow 16 4 supportsCase16_4Level1 = supportsCase16_4Level2 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
