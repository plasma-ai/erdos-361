module

public import Erdos361.Certificates.LiteralConductor.Case16_8Level3

/-! # Literal conductor certificates at order 16, target 8, level 4

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 40 admissible supports of size 4. -/
def supportsCase16_8Level4 : List (List ℕ) := [
  [1, 2, 9, 10],
  [1, 2, 13, 15],
  [1, 2, 14, 15],
  [1, 3, 9, 10],
  [1, 3, 9, 11],
  [1, 3, 9, 13],
  [1, 3, 11, 14],
  [1, 3, 11, 15],
  [1, 3, 13, 15],
  [1, 3, 14, 15],
  [1, 5, 9, 11],
  [1, 5, 9, 13],
  [1, 5, 10, 11],
  [1, 5, 11, 15],
  [1, 5, 13, 15],
  [1, 9, 10, 11],
  [2, 5, 7, 9],
  [2, 5, 7, 13],
  [2, 5, 10, 13],
  [2, 5, 13, 15],
  [2, 7, 9, 14],
  [3, 6, 7, 13],
  [3, 6, 10, 13],
  [3, 6, 11, 14],
  [3, 7, 9, 11],
  [3, 7, 9, 13],
  [3, 7, 11, 15],
  [3, 7, 13, 15],
  [3, 9, 10, 13],
  [3, 9, 11, 14],
  [5, 6, 7, 15],
  [5, 6, 10, 11],
  [5, 6, 11, 15],
  [5, 7, 9, 11],
  [5, 7, 9, 13],
  [5, 7, 11, 15],
  [5, 7, 13, 15],
  [6, 7, 13, 15],
  [6, 7, 14, 15],
  [7, 9, 11, 14],
]

/-- The 8 orbit certificates at this level. -/
def certsCase16_8Level4 : List Cert := [
  ⟨[3, 7, 11, 15], 6, [
    ⟨.reflection, [3, 3, 3, 15], 1⟩,
    ⟨.absent, [7, 7], 2⟩,
    ⟨.reflection, [7, 11, 11, 11], 2⟩,
    ⟨.target, [3, 3, 3, 15], 5⟩,
  ], [1, 3]⟩,
  ⟨[5, 6, 10, 11], 8, [
    ⟨.target, [6, 6, 6, 6], 1⟩,
    ⟨.reflection, [5, 5, 10, 10, 10], 2⟩,
    ⟨.reflection, [6, 6, 11, 11, 11, 11], 2⟩,
    ⟨.target, [5, 5, 5, 5, 10, 10], 1⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[5, 7, 9, 11], 2, [
    ⟨.reflection, [5, 5, 5, 9], 1⟩,
    ⟨.target, [5, 5, 5, 9], 1⟩,
    ⟨.absent, [7, 11], 2⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[5, 7, 11, 15], 6, [
    ⟨.reflection, [5, 5, 7, 7], 1⟩,
    ⟨.absent, [11, 11], 2⟩,
    ⟨.reflection, [11, 15, 15, 15], 2⟩,
    ⟨.target, [5, 5, 7, 7], 2⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[5, 7, 13, 15], 2, [
    ⟨.target, [5, 5, 7, 7], 1⟩,
    ⟨.reflection, [13, 13, 15, 15], 1⟩,
  ], [1, 5]⟩,
  ⟨[6, 7, 13, 15], 4, [
    ⟨.target, [6, 6, 6, 6], 1⟩,
    ⟨.absent, [7, 7], 2⟩,
    ⟨.reflection, [13, 13, 15, 15], 2⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
  ⟨[6, 7, 14, 15], 8, [
    ⟨.target, [14, 14, 14, 14], 1⟩,
    ⟨.target, [6, 6, 6, 6], 1⟩,
    ⟨.reflection, [6, 6, 7, 7, 7, 7], 2⟩,
    ⟨.reflection, [14, 14, 15, 15, 15, 15], 2⟩,
  ], [1, 3, 5, 7]⟩,
  ⟨[7, 9, 11, 14], 14, [
    ⟨.reflection, [7, 11, 11, 11], 2⟩,
    ⟨.reflection, [7, 7, 14, 14, 14], 4⟩,
    ⟨.site, [9], 6⟩,
    ⟨.absent, [9, 11], 8⟩,
    ⟨.reflection, [7, 7, 7, 7, 14, 14], 1⟩,
  ], [1, 3, 5, 7, 9, 11, 13, 15]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase16_8Level4 : (certsCase16_8Level4).all (certOK 16 8) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase16_8Level4 : levelOK 16 8 supportsCase16_8Level4 certsCase16_8Level4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase16_8Level3 : Dense.Kernel.grow 16 8 supportsCase16_8Level3 = supportsCase16_8Level4 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase16_8Level4 : Dense.Kernel.grow 16 8 supportsCase16_8Level4 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
