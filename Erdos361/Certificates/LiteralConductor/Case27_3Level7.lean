module

public import Erdos361.Certificates.LiteralConductor.Case27_3Level6

/-! # Literal conductor certificates at order 27, target 3, level 7

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 45 admissible supports of size 7. -/
def supportsCase27_3Level7 : List (List ℕ) := [
  [2, 4, 5, 6, 7, 8, 9],
  [2, 4, 5, 6, 7, 9, 11],
  [2, 4, 6, 8, 17, 21, 25],
  [2, 4, 6, 8, 21, 23, 25],
  [2, 4, 7, 9, 11, 18, 20],
  [2, 4, 8, 12, 17, 21, 25],
  [2, 4, 8, 12, 21, 23, 25],
  [2, 4, 9, 11, 16, 18, 20],
  [2, 4, 9, 11, 18, 20, 25],
  [2, 5, 7, 12, 17, 22, 24],
  [2, 5, 8, 13, 16, 18, 24],
  [2, 5, 8, 13, 16, 21, 24],
  [2, 5, 11, 13, 16, 18, 24],
  [2, 5, 11, 13, 16, 21, 24],
  [2, 6, 9, 13, 16, 20, 23],
  [2, 7, 9, 11, 13, 18, 20],
  [2, 7, 9, 11, 18, 20, 22],
  [2, 9, 11, 13, 16, 18, 20],
  [2, 9, 11, 13, 18, 20, 25],
  [2, 9, 11, 16, 18, 20, 22],
  [2, 9, 11, 18, 20, 22, 25],
  [2, 18, 20, 22, 23, 24, 25],
  [2, 20, 21, 22, 23, 24, 25],
  [4, 5, 8, 12, 16, 23, 24],
  [4, 7, 11, 14, 17, 18, 24],
  [4, 7, 11, 14, 17, 21, 24],
  [4, 7, 11, 14, 18, 20, 24],
  [4, 7, 11, 14, 20, 21, 24],
  [4, 8, 12, 16, 20, 23, 24],
  [5, 6, 11, 16, 17, 21, 22],
  [5, 7, 12, 14, 17, 22, 24],
  [5, 11, 12, 16, 17, 21, 22],
  [6, 7, 8, 13, 20, 21, 26],
  [6, 7, 13, 14, 20, 21, 26],
  [6, 9, 11, 14, 17, 22, 25],
  [6, 9, 11, 14, 20, 22, 25],
  [6, 9, 13, 16, 20, 23, 26],
  [6, 11, 16, 17, 21, 22, 26],
  [7, 8, 12, 13, 20, 21, 26],
  [7, 12, 13, 14, 20, 21, 26],
  [11, 12, 13, 14, 24, 25, 26],
  [11, 12, 16, 17, 21, 22, 26],
  [12, 13, 14, 23, 24, 25, 26],
  [18, 20, 22, 23, 24, 25, 26],
  [20, 21, 22, 23, 24, 25, 26],
]

/-- The 15 orbit certificates at this level. -/
def certsCase27_3Level7 : List Cert := [
  ⟨[2, 9, 11, 13, 18, 20, 25], 2, [
    ⟨.reflection, [11, 13, 13, 20], 1⟩,
    ⟨.target, [2, 2, 13, 13], 1⟩,
    ⟨.site, [9], 2⟩,
    ⟨.target, [11, 13, 13, 20], 1⟩,
    ⟨.absent, [18, 25], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[2, 9, 11, 16, 18, 20, 22], 2, [
    ⟨.target, [2, 11, 22, 22], 2⟩,
    ⟨.absent, [9, 16], 2⟩,
    ⟨.site, [18], 2⟩,
    ⟨.reflection, [20, 20, 22, 22], 1⟩,
  ], [1, 10, 19]⟩,
  ⟨[2, 9, 11, 18, 20, 22, 25], 2, [
    ⟨.site, [9], 2⟩,
    ⟨.target, [2, 11, 22, 22], 2⟩,
    ⟨.reflection, [20, 20, 22, 22], 1⟩,
    ⟨.absent, [18, 25], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[4, 7, 11, 14, 18, 20, 24], 2, [
    ⟨.reflection, [4, 4, 4, 18], 1⟩,
    ⟨.site, [11], 1⟩,
    ⟨.absent, [7, 14], 2⟩,
    ⟨.absent, [11, 18], 1⟩,
    ⟨.absent, [20, 24], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[4, 7, 11, 14, 20, 21, 24], 2, [
    ⟨.reflection, [4, 4, 11, 11], 1⟩,
    ⟨.target, [7, 7, 14, 14, 21, 21], 1⟩,
    ⟨.absent, [20, 24], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[6, 7, 13, 14, 20, 21, 26], 60, [
    ⟨.reflection, [6, 26, 26, 26], 15⟩,
    ⟨.target, [6, 6, 6, 6, 6], 6⟩,
    ⟨.reflection, [6, 13, 13, 13, 13, 26], 15⟩,
    ⟨.absent, [7, 7, 14], 30⟩,
    ⟨.absent, [20, 20, 20, 20, 20], 12⟩,
    ⟨.target, [21, 21, 21, 21], 10⟩,
    ⟨.target, [14, 14, 14, 21, 21], 10⟩,
  ], [1, 10, 19]⟩,
  ⟨[6, 9, 11, 14, 20, 22, 25], 4, [
    ⟨.target, [14, 20, 25, 25], 2⟩,
    ⟨.absent, [22, 22], 1⟩,
    ⟨.reflection, [14, 20, 25, 25], 2⟩,
    ⟨.target, [6, 6, 9, 9], 2⟩,
    ⟨.absent, [11, 11, 22], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[6, 9, 13, 16, 20, 23, 26], 2, [
    ⟨.reflection, [16, 16, 26, 26], 1⟩,
    ⟨.target, [6, 6, 9, 9], 1⟩,
    ⟨.absent, [13, 20, 23], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[6, 11, 16, 17, 21, 22, 26], 48, [
    ⟨.reflection, [6, 17, 17, 17], 16⟩,
    ⟨.absent, [11, 22, 22], 20⟩,
    ⟨.reflection, [6, 6, 6, 6, 11, 22], 8⟩,
    ⟨.target, [21, 21, 21, 21], 7⟩,
    ⟨.absent, [16, 26], 48⟩,
    ⟨.absent, [11, 21], 20⟩,
  ], [1, 10, 19]⟩,
  ⟨[7, 12, 13, 14, 20, 21, 26], 6, [
    ⟨.target, [12, 12, 13, 20], 3⟩,
    ⟨.target, [7, 12, 12, 26], 6⟩,
    ⟨.reflection, [12, 12, 13, 20], 3⟩,
    ⟨.target, [14, 14, 14, 14, 14, 14], 1⟩,
    ⟨.absent, [21, 21], 3⟩,
  ], [1, 10, 19]⟩,
  ⟨[11, 12, 13, 14, 24, 25, 26], 12, [
    ⟨.reflection, [12, 24, 24, 24], 1⟩,
    ⟨.target, [12, 24, 24, 24], 3⟩,
    ⟨.absent, [11, 26], 4⟩,
    ⟨.absent, [14, 14], 6⟩,
    ⟨.reflection, [11, 11, 11, 11, 13], 2⟩,
    ⟨.absent, [12, 13, 13, 26], 5⟩,
    ⟨.reflection, [12, 25, 25, 25, 25, 26], 3⟩,
  ], [1, 10, 19]⟩,
  ⟨[11, 12, 16, 17, 21, 22, 26], 8, [
    ⟨.reflection, [11, 12, 12, 22], 4⟩,
    ⟨.absent, [26, 26], 4⟩,
    ⟨.absent, [16, 16], 3⟩,
    ⟨.target, [16, 17, 17, 17, 17], 2⟩,
    ⟨.target, [21, 21, 21, 21], 2⟩,
    ⟨.target, [11, 12, 12, 22], 4⟩,
  ], [1, 10, 19]⟩,
  ⟨[12, 13, 14, 23, 24, 25, 26], 18, [
    ⟨.reflection, [12, 23, 23, 26], 7⟩,
    ⟨.reflection, [13, 13, 13, 24, 24, 24], 2⟩,
    ⟨.target, [13, 24, 24, 25, 25], 6⟩,
    ⟨.absent, [14, 14], 9⟩,
    ⟨.target, [12, 23, 23, 26], 11⟩,
    ⟨.absent, [13, 25], 6⟩,
  ], [1, 10, 19]⟩,
  ⟨[18, 20, 22, 23, 24, 25, 26], 2, [
    ⟨.reflection, [18, 18, 22, 26], 1⟩,
    ⟨.target, [20, 20, 20, 24], 2⟩,
    ⟨.target, [18, 18, 22, 26], 1⟩,
    ⟨.absent, [23, 25], 2⟩,
  ], [1, 10, 19]⟩,
  ⟨[20, 21, 22, 23, 24, 25, 26], 72, [
    ⟨.reflection, [20, 20, 20, 26, 26, 26], 6⟩,
    ⟨.target, [20, 20, 20, 24], 18⟩,
    ⟨.absent, [23, 25, 25], 24⟩,
    ⟨.reflection, [22, 22, 22, 22, 23], 16⟩,
    ⟨.reflection, [21, 21, 21, 23, 25], 14⟩,
    ⟨.absent, [22, 23], 8⟩,
    ⟨.target, [21, 21, 21, 23, 25], 10⟩,
    ⟨.absent, [24, 24, 26, 26], 27⟩,
  ], [1, 10, 19]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase27_3Level7 : (certsCase27_3Level7).all (certOK 27 3) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase27_3Level7 : levelOK 27 3 supportsCase27_3Level7 certsCase27_3Level7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase27_3Level6 : Dense.Kernel.grow 27 3 supportsCase27_3Level6 = supportsCase27_3Level7 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase27_3Level7 : Dense.Kernel.grow 27 3 supportsCase27_3Level7 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
