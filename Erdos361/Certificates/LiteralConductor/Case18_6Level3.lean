module

public import Erdos361.Certificates.LiteralConductor.Case18_6Level2

/-! # Literal conductor certificates at order 18, target 6, level 3

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 77 admissible supports of size 3. -/
def supportsCase18_6Level3 : List (List ℕ) := [
  [1, 7, 9],
  [1, 7, 11],
  [1, 7, 13],
  [1, 7, 15],
  [1, 9, 10],
  [1, 9, 11],
  [1, 9, 13],
  [1, 9, 16],
  [1, 9, 17],
  [1, 10, 11],
  [1, 10, 15],
  [1, 10, 17],
  [1, 11, 15],
  [1, 11, 16],
  [1, 11, 17],
  [1, 13, 15],
  [1, 13, 17],
  [1, 15, 16],
  [1, 15, 17],
  [1, 16, 17],
  [4, 5, 7],
  [4, 5, 9],
  [4, 5, 11],
  [4, 5, 13],
  [4, 5, 17],
  [4, 7, 9],
  [4, 7, 11],
  [4, 7, 15],
  [4, 9, 13],
  [4, 9, 17],
  [4, 11, 15],
  [4, 11, 17],
  [4, 13, 15],
  [4, 13, 17],
  [4, 15, 17],
  [5, 7, 9],
  [5, 7, 11],
  [5, 7, 13],
  [5, 7, 15],
  [5, 7, 16],
  [5, 9, 11],
  [5, 9, 13],
  [5, 9, 16],
  [5, 9, 17],
  [5, 10, 11],
  [5, 10, 13],
  [5, 10, 15],
  [5, 10, 17],
  [5, 11, 15],
  [5, 11, 16],
  [5, 11, 17],
  [5, 13, 15],
  [5, 13, 17],
  [5, 15, 16],
  [5, 15, 17],
  [5, 16, 17],
  [7, 9, 11],
  [7, 9, 13],
  [7, 9, 16],
  [7, 11, 15],
  [7, 11, 16],
  [7, 13, 15],
  [7, 15, 16],
  [9, 10, 11],
  [9, 10, 13],
  [9, 10, 17],
  [9, 11, 16],
  [9, 11, 17],
  [9, 13, 17],
  [10, 11, 15],
  [10, 11, 17],
  [10, 13, 15],
  [10, 13, 17],
  [11, 15, 17],
  [11, 16, 17],
  [13, 15, 17],
  [15, 16, 17],
]

/-- The 27 orbit certificates at this level. -/
def certsCase18_6Level3 : List Cert := [
  ⟨[1, 7, 13], 6, [
    ⟨.reflection, [1, 1, 1, 1, 1, 1], 1⟩,
    ⟨.reflection, [7, 7, 7, 13, 13, 13], 2⟩,
  ], [1]⟩,
  ⟨[5, 7, 13], 2, [
    ⟨.reflection, [5, 5, 7, 7], 1⟩,
    ⟨.absent, [13, 13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 7, 16], 2, [
    ⟨.reflection, [5, 5, 7, 7], 1⟩,
    ⟨.site, [16], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 10, 13], 6, [
    ⟨.site, [0], 4⟩,
    ⟨.absent, [5, 5, 5], 2⟩,
    ⟨.reflection, [10, 10, 10, 10, 10, 10], 1⟩,
    ⟨.absent, [13, 13], 3⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 11, 17], 50, [
    ⟨.site, [0], 14⟩,
    ⟨.reflection, [5, 5, 5, 5, 5, 17], 10⟩,
    ⟨.absent, [11, 11], 21⟩,
    ⟨.reflection, [11, 17, 17, 17, 17, 17], 8⟩,
  ], [1]⟩,
  ⟨[5, 13, 17], 2, [
    ⟨.reflection, [13, 13, 17, 17], 1⟩,
    ⟨.absent, [5, 5], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 16, 17], 6, [
    ⟨.reflection, [5, 5, 16, 16], 1⟩,
    ⟨.absent, [16, 17], 2⟩,
    ⟨.reflection, [5, 5, 16, 17, 17], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 9, 11], 14, [
    ⟨.reflection, [9, 11, 11, 11], 6⟩,
    ⟨.reflection, [7, 7, 7, 7, 7, 7], 1⟩,
    ⟨.absent, [7, 9], 8⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 9, 13], 2, [
    ⟨.reflection, [7, 9, 13, 13], 1⟩,
    ⟨.target, [7, 9, 13, 13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 9, 16], 6, [
    ⟨.site, [0], 2⟩,
    ⟨.reflection, [7, 7, 7, 7, 7, 7], 1⟩,
    ⟨.site, [9], 6⟩,
    ⟨.reflection, [16, 16, 16, 16, 16, 16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 11, 15], 6, [
    ⟨.reflection, [15, 15, 15, 15], 2⟩,
    ⟨.reflection, [7, 7, 7, 7, 7, 7], 1⟩,
    ⟨.site, [11], 6⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 11, 16], 14, [
    ⟨.absent, [7, 16], 8⟩,
    ⟨.reflection, [7, 7, 7, 7, 7, 7], 1⟩,
    ⟨.reflection, [11, 11, 11, 11, 16], 6⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 13, 15], 2, [
    ⟨.reflection, [7, 7, 13, 15], 1⟩,
    ⟨.target, [7, 7, 13, 15], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 15, 16], 2, [
    ⟨.absent, [7, 16], 1⟩,
    ⟨.reflection, [7, 7, 15, 15, 16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 10, 11], 2, [
    ⟨.reflection, [9, 11, 11, 11], 1⟩,
    ⟨.absent, [9, 10], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 10, 13], 2, [
    ⟨.reflection, [9, 10, 10, 13], 1⟩,
    ⟨.target, [9, 10, 10, 13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 11, 16], 4, [
    ⟨.reflection, [9, 11, 11, 11], 2⟩,
    ⟨.absent, [16, 16], 1⟩,
    ⟨.absent, [9, 16], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 11, 17], 4, [
    ⟨.reflection, [9, 11, 11, 11], 2⟩,
    ⟨.absent, [17, 17], 1⟩,
    ⟨.absent, [9, 17], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 13, 17], 2, [
    ⟨.reflection, [9, 17, 17, 17], 1⟩,
    ⟨.absent, [9, 13], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[10, 11, 15], 2, [
    ⟨.reflection, [10, 10, 11, 11], 1⟩,
    ⟨.absent, [15, 15], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[10, 11, 17], 2, [
    ⟨.reflection, [10, 10, 11, 11], 1⟩,
    ⟨.absent, [17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[10, 13, 15], 6, [
    ⟨.reflection, [15, 15, 15, 15], 1⟩,
    ⟨.reflection, [10, 10, 10, 15, 15], 2⟩,
    ⟨.absent, [13, 13], 3⟩,
  ], [1, 7, 13]⟩,
  ⟨[10, 13, 17], 6, [
    ⟨.reflection, [13, 13, 17, 17], 3⟩,
    ⟨.target, [10, 10, 10, 10, 10, 10], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[11, 15, 17], 2, [
    ⟨.reflection, [11, 15, 17, 17], 1⟩,
    ⟨.target, [11, 15, 17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[11, 16, 17], 2, [
    ⟨.reflection, [11, 16, 16, 17], 1⟩,
    ⟨.target, [11, 16, 16, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[13, 15, 17], 2, [
    ⟨.reflection, [13, 13, 17, 17], 1⟩,
    ⟨.site, [15], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[15, 16, 17], 4, [
    ⟨.site, [16], 1⟩,
    ⟨.reflection, [15, 15, 15, 16, 17], 2⟩,
    ⟨.absent, [16, 17, 17], 1⟩,
  ], [1, 7, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase18_6Level3 : (certsCase18_6Level3).all (certOK 18 6) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase18_6Level3 : levelOK 18 6 supportsCase18_6Level3 certsCase18_6Level3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase18_6Level2 : Dense.Kernel.grow 18 6 supportsCase18_6Level2 = supportsCase18_6Level3 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
