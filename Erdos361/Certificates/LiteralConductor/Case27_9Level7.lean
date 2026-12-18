module

public import Erdos361.Certificates.LiteralConductor.Case27_9Level6

/-! # Literal conductor certificates at order 27, target 9, level 7

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 45 admissible supports of size 7. -/
def supportsCase27_9Level7 : List (List ℕ) := [
  [1, 2, 13, 14, 15, 16, 26],
  [1, 2, 14, 15, 16, 25, 26],
  [1, 2, 20, 22, 24, 25, 26],
  [1, 2, 22, 23, 24, 25, 26],
  [1, 5, 6, 10, 11, 17, 22],
  [1, 5, 6, 10, 11, 22, 23],
  [1, 5, 6, 10, 14, 19, 23],
  [1, 5, 6, 11, 16, 17, 22],
  [1, 5, 6, 11, 16, 22, 23],
  [1, 5, 6, 13, 14, 19, 20],
  [1, 5, 10, 14, 15, 19, 23],
  [1, 5, 10, 14, 19, 23, 24],
  [1, 6, 13, 14, 19, 20, 26],
  [1, 13, 14, 15, 16, 17, 26],
  [1, 14, 15, 16, 17, 25, 26],
  [2, 4, 6, 8, 10, 19, 23],
  [2, 4, 6, 8, 10, 23, 25],
  [2, 4, 6, 10, 14, 19, 23],
  [2, 4, 6, 10, 14, 23, 25],
  [2, 4, 6, 11, 13, 20, 22],
  [2, 4, 11, 13, 15, 20, 22],
  [2, 4, 11, 13, 20, 22, 24],
  [2, 4, 20, 22, 24, 25, 26],
  [2, 4, 22, 23, 24, 25, 26],
  [2, 8, 11, 13, 16, 19, 24],
  [2, 8, 11, 13, 16, 22, 24],
  [4, 7, 8, 11, 15, 19, 23],
  [4, 7, 8, 15, 19, 23, 26],
  [4, 7, 10, 11, 17, 20, 24],
  [4, 7, 10, 14, 17, 20, 24],
  [4, 7, 11, 13, 17, 20, 24],
  [4, 7, 13, 14, 17, 20, 24],
  [5, 6, 7, 13, 14, 19, 20],
  [5, 7, 8, 10, 15, 17, 25],
  [5, 7, 10, 15, 17, 20, 25],
  [5, 8, 10, 15, 17, 22, 25],
  [5, 8, 11, 13, 16, 19, 24],
  [5, 8, 11, 13, 16, 22, 24],
  [5, 10, 15, 17, 20, 22, 25],
  [6, 7, 8, 16, 17, 25, 26],
  [6, 7, 13, 14, 19, 20, 26],
  [7, 8, 11, 15, 16, 19, 23],
  [7, 8, 15, 16, 17, 25, 26],
  [7, 8, 15, 16, 19, 23, 26],
  [7, 8, 16, 17, 24, 25, 26],
]

/-- The 7 orbit certificates at this level. -/
def certsCase27_9Level7 : List Cert := [
  ⟨[5, 8, 10, 15, 17, 22, 25], 12, [
    ⟨.target, [5, 8, 8, 15], 8⟩,
    ⟨.absent, [10, 10], 5⟩,
    ⟨.reflection, [5, 5, 8, 8, 10], 2⟩,
    ⟨.absent, [17, 22], 12⟩,
    ⟨.reflection, [15, 25, 25, 25], 4⟩,
  ], [1, 4, 7, 10, 13, 16, 19, 22, 25]⟩,
  ⟨[6, 7, 8, 16, 17, 25, 26], 6, [
    ⟨.target, [16, 25, 25, 26, 26, 26], 1⟩,
    ⟨.target, [6, 6, 8, 8, 8], 2⟩,
    ⟨.target, [6, 6, 7, 17], 6⟩,
    ⟨.reflection, [6, 16, 16, 25], 2⟩,
    ⟨.reflection, [16, 25, 25, 26, 26, 26], 1⟩,
  ], [1, 4, 7]⟩,
  ⟨[6, 7, 13, 14, 19, 20, 26], 18, [
    ⟨.reflection, [6, 19, 19, 19], 3⟩,
    ⟨.target, [6, 6, 6, 6, 6, 6], 2⟩,
    ⟨.reflection, [13, 13, 13, 26, 26, 26], 6⟩,
    ⟨.absent, [7, 14], 18⟩,
    ⟨.target, [6, 19, 19, 19], 3⟩,
    ⟨.absent, [20, 20, 20, 20, 20, 20], 3⟩,
  ], [1, 4, 7, 10, 13, 16, 19, 22, 25]⟩,
  ⟨[7, 8, 11, 15, 16, 19, 23], 6, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.target, [7, 7, 7, 15], 3⟩,
    ⟨.reflection, [15, 16, 16, 16], 2⟩,
    ⟨.target, [11, 11, 11, 19, 19, 19], 2⟩,
    ⟨.absent, [8, 23], 6⟩,
  ], [1, 4, 7, 10, 13, 16, 19, 22, 25]⟩,
  ⟨[7, 8, 15, 16, 17, 25, 26], 6, [
    ⟨.reflection, [7, 7, 7, 15], 1⟩,
    ⟨.target, [7, 7, 7, 15], 1⟩,
    ⟨.absent, [8, 8, 8], 2⟩,
    ⟨.absent, [15, 15], 1⟩,
    ⟨.absent, [16, 17], 6⟩,
    ⟨.reflection, [15, 25, 25, 25], 2⟩,
    ⟨.absent, [26, 26, 26], 2⟩,
  ], [1, 4, 7]⟩,
  ⟨[7, 8, 15, 16, 19, 23, 26], 4, [
    ⟨.reflection, [7, 7, 7, 15], 2⟩,
    ⟨.absent, [16, 16], 1⟩,
    ⟨.absent, [8, 23], 2⟩,
    ⟨.absent, [8, 16], 2⟩,
    ⟨.absent, [15, 23], 2⟩,
    ⟨.absent, [19, 26], 4⟩,
  ], [1, 4, 7, 10, 13, 16, 19, 22, 25]⟩,
  ⟨[7, 8, 16, 17, 24, 25, 26], 6, [
    ⟨.reflection, [16, 24, 25, 25], 3⟩,
    ⟨.target, [7, 7, 24, 25], 3⟩,
    ⟨.target, [16, 16, 16, 17, 26, 26], 1⟩,
    ⟨.absent, [8, 8, 17], 1⟩,
    ⟨.absent, [17, 17, 26], 2⟩,
    ⟨.absent, [8, 8, 26], 2⟩,
  ], [1, 4, 7]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase27_9Level7 : (certsCase27_9Level7).all (certOK 27 9) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase27_9Level7 : levelOK 27 9 supportsCase27_9Level7 certsCase27_9Level7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase27_9Level6 : Dense.Kernel.grow 27 9 supportsCase27_9Level6 = supportsCase27_9Level7 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase27_9Level7 : Dense.Kernel.grow 27 9 supportsCase27_9Level7 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
