module

public import Erdos361.Certificates.LiteralConductor.Case16_4Level3

/-! # Literal conductor certificates at order 16, target 4, level 4

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 40 admissible supports of size 4. -/
def supportsCase16_4Level4 : List (List ℕ) := [
  [1, 5, 6, 11],
  [1, 5, 7, 9],
  [1, 5, 7, 11],
  [1, 5, 8, 9],
  [1, 5, 8, 13],
  [1, 5, 9, 13],
  [1, 5, 11, 13],
  [1, 7, 8, 9],
  [1, 7, 8, 15],
  [1, 7, 9, 14],
  [1, 7, 9, 15],
  [1, 7, 11, 15],
  [1, 8, 9, 13],
  [1, 8, 9, 15],
  [1, 9, 13, 15],
  [1, 9, 14, 15],
  [1, 11, 13, 15],
  [1, 13, 14, 15],
  [3, 5, 6, 13],
  [3, 5, 7, 9],
  [3, 5, 7, 11],
  [3, 5, 8, 11],
  [3, 5, 8, 13],
  [3, 5, 9, 13],
  [3, 5, 11, 13],
  [3, 6, 9, 13],
  [3, 7, 8, 11],
  [3, 7, 8, 15],
  [3, 7, 9, 15],
  [3, 7, 11, 15],
  [3, 8, 11, 13],
  [3, 8, 11, 15],
  [3, 9, 13, 15],
  [3, 11, 13, 15],
  [5, 6, 11, 13],
  [5, 7, 9, 14],
  [5, 8, 9, 13],
  [5, 8, 11, 13],
  [7, 8, 9, 15],
  [7, 8, 11, 15],
]

/-- The 12 orbit certificates at this level. -/
def certsCase16_4Level4 : List Cert := [
  ⟨[1, 5, 9, 13], 2, [
    ⟨.reflection, [5, 5, 13, 13], 1⟩,
    ⟨.absent, [1, 9], 2⟩,
  ], [1]⟩,
  ⟨[3, 5, 9, 13], 2, [
    ⟨.reflection, [3, 3, 5, 9], 1⟩,
    ⟨.target, [3, 3, 5, 9], 1⟩,
    ⟨.absent, [5, 13], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[3, 5, 11, 13], 2, [
    ⟨.reflection, [3, 3, 3, 11], 1⟩,
    ⟨.target, [3, 3, 3, 11], 1⟩,
    ⟨.absent, [5, 13], 2⟩,
  ], [1, 5]⟩,
  ⟨[3, 7, 11, 15], 6, [
    ⟨.reflection, [3, 3, 3, 11], 2⟩,
    ⟨.target, [7, 7, 7, 15], 1⟩,
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.absent, [11, 15], 4⟩,
  ], [1]⟩,
  ⟨[3, 9, 13, 15], 4, [
    ⟨.reflection, [3, 3, 15, 15], 1⟩,
    ⟨.target, [3, 3, 15, 15], 1⟩,
    ⟨.reflection, [9, 9, 9, 9], 1⟩,
    ⟨.absent, [13, 13], 2⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[3, 11, 13, 15], 4, [
    ⟨.reflection, [3, 3, 3, 11], 2⟩,
    ⟨.absent, [11, 15], 1⟩,
    ⟨.absent, [11, 13], 1⟩,
    ⟨.absent, [13, 15], 3⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 6, 11, 13], 4, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.reflection, [5, 6, 6, 6, 13], 1⟩,
    ⟨.absent, [6, 11], 1⟩,
    ⟨.absent, [11, 13], 3⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 7, 9, 14], 36, [
    ⟨.reflection, [9, 9, 9, 9], 2⟩,
    ⟨.reflection, [14, 14, 14, 14, 14, 14], 4⟩,
    ⟨.reflection, [5, 5, 5, 7, 14], 12⟩,
    ⟨.absent, [7, 7, 7, 7], 6⟩,
    ⟨.target, [9, 9, 9, 9], 7⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 8, 9, 13], 4, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [8, 9], 4⟩,
    ⟨.reflection, [13, 13, 13, 13], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[5, 8, 11, 13], 4, [
    ⟨.reflection, [5, 5, 5, 5], 1⟩,
    ⟨.absent, [8, 11], 4⟩,
    ⟨.reflection, [13, 13, 13, 13], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 8, 9, 15], 2, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.absent, [8, 9], 2⟩,
    ⟨.target, [7, 7, 7, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
  ⟨[7, 8, 11, 15], 2, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.absent, [8, 11], 2⟩,
    ⟨.target, [7, 7, 7, 15], 1⟩,
  ], [1, 5, 9, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_4Level4 : (certsCase16_4Level4).all (certOK 16 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_4Level4 : levelOK 16 4 supportsCase16_4Level4 certsCase16_4Level4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_4Level3 : Dense.Kernel.grow 16 4 supportsCase16_4Level3 = supportsCase16_4Level4 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
