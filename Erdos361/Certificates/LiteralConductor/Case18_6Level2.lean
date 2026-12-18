module

public import Erdos361.Certificates.LiteralConductor.Case18_6Level1

/-! # Literal conductor certificates at order 18, target 6, level 2

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 45 admissible supports of size 2. -/
def supportsCase18_6Level2 : List (List ℕ) := [
  [1, 7],
  [1, 9],
  [1, 10],
  [1, 11],
  [1, 13],
  [1, 15],
  [1, 16],
  [1, 17],
  [4, 5],
  [4, 7],
  [4, 9],
  [4, 11],
  [4, 13],
  [4, 15],
  [4, 17],
  [5, 7],
  [5, 9],
  [5, 10],
  [5, 11],
  [5, 13],
  [5, 15],
  [5, 16],
  [5, 17],
  [7, 9],
  [7, 11],
  [7, 13],
  [7, 15],
  [7, 16],
  [9, 10],
  [9, 11],
  [9, 13],
  [9, 16],
  [9, 17],
  [10, 11],
  [10, 13],
  [10, 15],
  [10, 17],
  [11, 15],
  [11, 16],
  [11, 17],
  [13, 15],
  [13, 17],
  [15, 16],
  [15, 17],
  [16, 17],
]

/-- The 15 orbit certificates at this level. -/
def certsCase18_6Level2 : List Cert := [
  ⟨[7, 11], 6, [
    ⟨.site, [0], 4⟩,
    ⟨.reflection, [7, 7, 7, 7, 7, 7], 1⟩,
    ⟨.absent, [11, 11], 3⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 13], 6, [
    ⟨.site, [0], 4⟩,
    ⟨.reflection, [7, 7, 7, 7, 7, 7], 1⟩,
    ⟨.absent, [13, 13], 3⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 16], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.absent, [7, 16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 13], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.absent, [9, 13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 16], 1, [
    ⟨.site, [0], 1⟩,
    ⟨.absent, [9, 16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 17], 2, [
    ⟨.reflection, [9, 17, 17, 17], 1⟩,
    ⟨.target, [9, 17, 17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[10, 11], 2, [
    ⟨.reflection, [10, 10, 11, 11], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[10, 13], 6, [
    ⟨.site, [0], 4⟩,
    ⟨.reflection, [10, 10, 10, 10, 10, 10], 1⟩,
    ⟨.absent, [13, 13], 3⟩,
  ], [1, 7, 13]⟩,
  ⟨[11, 16], 8, [
    ⟨.site, [0], 2⟩,
    ⟨.reflection, [11, 11, 11, 11, 16], 2⟩,
    ⟨.reflection, [16, 16, 16, 16, 16, 16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[11, 17], 4, [
    ⟨.site, [0], 2⟩,
    ⟨.reflection, [11, 11, 11, 11, 17, 17], 1⟩,
    ⟨.absent, [17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[13, 15], 6, [
    ⟨.reflection, [15, 15, 15, 15], 2⟩,
    ⟨.reflection, [13, 13, 13, 13, 13, 13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[13, 17], 2, [
    ⟨.reflection, [13, 13, 17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[15, 16], 6, [
    ⟨.reflection, [15, 15, 15, 15], 1⟩,
    ⟨.reflection, [15, 15, 16, 16, 16], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[15, 17], 2, [
    ⟨.reflection, [15, 15, 15, 15], 1⟩,
    ⟨.absent, [17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[16, 17], 6, [
    ⟨.site, [0], 4⟩,
    ⟨.reflection, [16, 16, 16, 16, 16, 16], 1⟩,
    ⟨.absent, [17, 17, 17], 2⟩,
  ], [1, 7, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase18_6Level2 : (certsCase18_6Level2).all (certOK 18 6) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase18_6Level2 : levelOK 18 6 supportsCase18_6Level2 certsCase18_6Level2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase18_6Level1 : Dense.Kernel.grow 18 6 supportsCase18_6Level1 = supportsCase18_6Level2 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
