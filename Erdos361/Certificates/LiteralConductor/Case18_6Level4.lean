module

public import Erdos361.Certificates.LiteralConductor.Case18_6Level3

/-! # Literal conductor certificates at order 18, target 6, level 4

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 46 admissible supports of size 4. -/
def supportsCase18_6Level4 : List (List ℕ) := [
  [1, 7, 9, 11],
  [1, 7, 9, 13],
  [1, 7, 11, 15],
  [1, 7, 13, 15],
  [1, 9, 10, 11],
  [1, 9, 10, 17],
  [1, 9, 11, 16],
  [1, 9, 11, 17],
  [1, 9, 13, 17],
  [1, 10, 11, 15],
  [1, 10, 11, 17],
  [1, 11, 15, 17],
  [1, 11, 16, 17],
  [1, 13, 15, 17],
  [1, 15, 16, 17],
  [4, 5, 7, 9],
  [4, 5, 7, 11],
  [4, 5, 9, 13],
  [4, 5, 9, 17],
  [4, 5, 11, 17],
  [4, 5, 13, 17],
  [4, 7, 11, 15],
  [4, 9, 13, 17],
  [4, 11, 15, 17],
  [4, 13, 15, 17],
  [5, 7, 9, 11],
  [5, 7, 9, 13],
  [5, 7, 9, 16],
  [5, 7, 11, 15],
  [5, 7, 11, 16],
  [5, 7, 13, 15],
  [5, 7, 15, 16],
  [5, 9, 11, 16],
  [5, 9, 11, 17],
  [5, 9, 13, 17],
  [5, 10, 11, 15],
  [5, 10, 11, 17],
  [5, 10, 13, 15],
  [5, 10, 13, 17],
  [5, 11, 15, 17],
  [5, 11, 16, 17],
  [5, 13, 15, 17],
  [5, 15, 16, 17],
  [7, 9, 11, 16],
  [9, 10, 11, 17],
  [9, 10, 13, 17],
]

/-- The 18 orbit certificates at this level. -/
def certsCase18_6Level4 : List Cert := [
  ⟨[1, 7, 9, 13], 2, [
    ⟨.reflection, [1, 1, 9, 13], 1⟩,
    ⟨.site, [7], 2⟩,
    ⟨.target, [1, 1, 9, 13], 1⟩,
  ], [1]⟩,
  ⟨[1, 7, 13, 15], 2, [
    ⟨.reflection, [1, 1, 7, 15], 1⟩,
    ⟨.target, [1, 1, 7, 15], 1⟩,
    ⟨.site, [13], 2⟩,
  ], [1]⟩,
  ⟨[5, 7, 9, 13], 4, [
    ⟨.reflection, [5, 5, 5, 9], 2⟩,
    ⟨.absent, [13, 13], 1⟩,
    ⟨.absent, [7, 9], 2⟩,
    ⟨.absent, [7, 13], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 7, 9, 16], 2, [
    ⟨.reflection, [5, 5, 7, 9, 16], 1⟩,
    ⟨.target, [5, 5, 7, 9, 16], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 7, 11, 16], 2, [
    ⟨.reflection, [5, 5, 7, 7], 1⟩,
    ⟨.absent, [11, 16], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 7, 13, 15], 2, [
    ⟨.reflection, [5, 5, 7, 7], 1⟩,
    ⟨.absent, [13, 13], 1⟩,
    ⟨.site, [15], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 7, 15, 16], 2, [
    ⟨.reflection, [5, 5, 7, 7], 1⟩,
    ⟨.absent, [15, 16], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 9, 11, 17], 6, [
    ⟨.reflection, [5, 5, 5, 9], 1⟩,
    ⟨.absent, [11, 11], 2⟩,
    ⟨.target, [5, 5, 5, 9], 1⟩,
    ⟨.absent, [9, 11], 2⟩,
    ⟨.reflection, [9, 17, 17, 17], 2⟩,
  ], [1]⟩,
  ⟨[5, 9, 13, 17], 2, [
    ⟨.reflection, [5, 5, 5, 9], 1⟩,
    ⟨.target, [5, 5, 5, 9], 1⟩,
    ⟨.absent, [13, 17], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 10, 13, 15], 6, [
    ⟨.reflection, [5, 5, 5, 15, 15, 15], 2⟩,
    ⟨.reflection, [10, 10, 10, 10, 10, 10], 1⟩,
    ⟨.absent, [13, 13], 3⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 10, 13, 17], 2, [
    ⟨.reflection, [5, 10, 10, 17], 1⟩,
    ⟨.target, [5, 10, 10, 17], 1⟩,
    ⟨.absent, [13, 13], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 11, 15, 17], 2, [
    ⟨.reflection, [5, 5, 15, 17], 1⟩,
    ⟨.site, [11], 2⟩,
    ⟨.target, [5, 5, 15, 17], 1⟩,
  ], [1]⟩,
  ⟨[5, 11, 16, 17], 2, [
    ⟨.reflection, [11, 16, 16, 17], 1⟩,
    ⟨.target, [5, 5, 16, 16], 1⟩,
    ⟨.target, [11, 16, 16, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 13, 15, 17], 2, [
    ⟨.reflection, [5, 5, 15, 17], 1⟩,
    ⟨.absent, [13, 13], 1⟩,
    ⟨.target, [5, 5, 15, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[5, 15, 16, 17], 6, [
    ⟨.reflection, [5, 5, 15, 17], 2⟩,
    ⟨.reflection, [5, 5, 16, 17, 17], 1⟩,
    ⟨.absent, [15, 16], 4⟩,
    ⟨.target, [5, 5, 16, 17, 17], 1⟩,
  ], [1, 7, 13]⟩,
  ⟨[7, 9, 11, 16], 2, [
    ⟨.reflection, [9, 11, 11, 11], 1⟩,
    ⟨.target, [9, 11, 11, 11], 1⟩,
    ⟨.absent, [7, 16], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 10, 11, 17], 8, [
    ⟨.reflection, [9, 11, 11, 11], 2⟩,
    ⟨.absent, [17, 17], 3⟩,
    ⟨.absent, [9, 10], 6⟩,
    ⟨.reflection, [10, 11, 11, 11, 17], 2⟩,
  ], [1, 7, 13]⟩,
  ⟨[9, 10, 13, 17], 2, [
    ⟨.reflection, [9, 10, 10, 13], 1⟩,
    ⟨.target, [9, 10, 10, 13], 1⟩,
    ⟨.absent, [17, 17], 1⟩,
  ], [1, 7, 13]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase18_6Level4 : (certsCase18_6Level4).all (certOK 18 6) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase18_6Level4 : levelOK 18 6 supportsCase18_6Level4 certsCase18_6Level4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase18_6Level3 : Dense.Kernel.grow 18 6 supportsCase18_6Level3 = supportsCase18_6Level4 := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
