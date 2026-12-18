module

public import Erdos361.Certificates.LiteralConductor.Case25_5Level6

/-! # Literal conductor certificates at order 25, target 5, level 7

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The 30 admissible supports of size 7. -/
def supportsCase25_5Level7 : List (List ℕ) := [
  [1, 6, 7, 8, 13, 19, 20],
  [1, 6, 7, 13, 14, 19, 20],
  [1, 7, 8, 12, 13, 19, 20],
  [1, 7, 12, 13, 14, 19, 20],
  [1, 8, 9, 16, 17, 18, 24],
  [1, 11, 12, 13, 14, 23, 24],
  [1, 12, 13, 14, 22, 23, 24],
  [1, 18, 20, 21, 22, 23, 24],
  [1, 19, 20, 21, 22, 23, 24],
  [2, 4, 6, 8, 19, 21, 23],
  [2, 4, 7, 9, 11, 18, 20],
  [2, 4, 8, 12, 19, 21, 23],
  [2, 4, 9, 11, 16, 18, 20],
  [2, 7, 9, 11, 13, 18, 20],
  [2, 8, 9, 16, 17, 18, 24],
  [2, 9, 11, 13, 16, 18, 20],
  [2, 18, 20, 21, 22, 23, 24],
  [2, 19, 20, 21, 22, 23, 24],
  [3, 4, 7, 11, 14, 17, 18],
  [3, 4, 7, 11, 14, 18, 21],
  [3, 4, 8, 12, 16, 17, 20],
  [3, 4, 8, 12, 16, 20, 21],
  [3, 6, 7, 9, 13, 19, 22],
  [3, 6, 9, 11, 14, 17, 20],
  [3, 6, 9, 13, 16, 19, 22],
  [3, 6, 9, 14, 17, 20, 22],
  [3, 6, 11, 14, 17, 20, 23],
  [3, 6, 14, 17, 20, 22, 23],
  [4, 8, 12, 16, 17, 20, 24],
  [4, 8, 12, 16, 20, 21, 24],
]

/-- The 6 orbit certificates at this level. -/
def certsCase25_5Level7 : List Cert := [
  ⟨[3, 6, 7, 9, 13, 19, 22], 10, [
    ⟨.target, [7, 7, 19, 22], 5⟩,
    ⟨.absent, [9, 9], 5⟩,
    ⟨.target, [6, 6, 6, 6, 6], 2⟩,
    ⟨.target, [3, 7, 7, 13], 10⟩,
    ⟨.reflection, [7, 7, 19, 22], 5⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[3, 6, 9, 13, 16, 19, 22], 10, [
    ⟨.reflection, [3, 9, 9, 9], 2⟩,
    ⟨.reflection, [3, 3, 3, 3, 9, 9], 1⟩,
    ⟨.reflection, [6, 6, 6, 6, 6], 2⟩,
    ⟨.target, [3, 3, 3, 3, 9, 9], 1⟩,
    ⟨.absent, [16, 19], 10⟩,
    ⟨.absent, [13, 22], 10⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[3, 6, 11, 14, 17, 20, 23], 8, [
    ⟨.reflection, [3, 6, 23, 23], 4⟩,
    ⟨.absent, [17, 20], 5⟩,
    ⟨.target, [3, 6, 23, 23], 4⟩,
    ⟨.absent, [11, 11], 4⟩,
    ⟨.target, [14, 14, 17, 20, 20, 20], 1⟩,
    ⟨.absent, [14, 14, 14, 17], 2⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[3, 6, 14, 17, 20, 22, 23], 2, [
    ⟨.reflection, [3, 6, 23, 23], 1⟩,
    ⟨.target, [3, 6, 23, 23], 1⟩,
    ⟨.absent, [17, 20], 2⟩,
    ⟨.absent, [14, 22], 2⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[4, 8, 12, 16, 17, 20, 24], 42, [
    ⟨.target, [4, 4, 24, 24, 24], 10⟩,
    ⟨.target, [4, 17, 17, 17], 22⟩,
    ⟨.reflection, [16, 16, 24, 24], 6⟩,
    ⟨.reflection, [8, 8, 8, 16, 20, 20], 6⟩,
    ⟨.reflection, [12, 12, 12, 12, 16, 16], 9⟩,
    ⟨.target, [8, 8, 8, 16, 20, 20], 6⟩,
    ⟨.target, [8, 12, 20, 20, 20], 6⟩,
  ], [1, 6, 11, 16, 21]⟩,
  ⟨[4, 8, 12, 16, 20, 21, 24], 60, [
    ⟨.reflection, [8, 24, 24, 24], 30⟩,
    ⟨.target, [20, 20, 20, 20], 7⟩,
    ⟨.target, [12, 12, 12, 12, 12, 20], 12⟩,
    ⟨.target, [8, 8, 16, 16, 16, 16], 15⟩,
    ⟨.absent, [21, 21], 30⟩,
    ⟨.target, [4, 4, 4, 20, 24, 24], 20⟩,
  ], [1, 6, 11, 16, 21]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every dual certificate at this level passes the width check. -/
theorem dualsCase25_5Level7 : (certsCase25_5Level7).all (certOK 25 5) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Unit images of the representatives cover this level. -/
theorem coverCase25_5Level7 : levelOK 25 5 supportsCase25_5Level7 certsCase25_5Level7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The preceding support level grows to this one. -/
theorem growCase25_5Level6 : Dense.Kernel.grow 25 5 supportsCase25_5Level6 = supportsCase25_5Level7 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The last support level has no children. -/
theorem growCase25_5Level7 : Dense.Kernel.grow 25 5 supportsCase25_5Level7 = [] := by
  decide +kernel

end Erdos361.Certificates.LiteralConductor
