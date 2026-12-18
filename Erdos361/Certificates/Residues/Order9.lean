module

public import Erdos361.Certificates.Residues.Checker

/-! # Short-prefix certificates at residue order 9 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The word certificates at target 3 on strip 1. -/
def order9Target3Strip1 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[1], 3, [
    ⟨true, [1, 1, 1], 1⟩,
  ]⟩,
  ⟨[2], 6, [
    ⟨true, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[4], 3, [
    ⟨true, [4, 4, 4], 1⟩,
  ]⟩,
  ⟨[5], 6, [
    ⟨true, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7], 3, [
    ⟨true, [7, 7, 7], 1⟩,
  ]⟩,
  ⟨[8], 6, [
    ⟨true, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[1, 4], 6, [
    ⟨true, [1, 1, 1], 2⟩,
    ⟨false, [4, 4, 4], 1⟩,
    ⟨true, [4, 4, 4], 1⟩,
  ]⟩,
  ⟨[1, 5], 2, [
    ⟨true, [1, 1, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7], 6, [
    ⟨true, [1, 1, 1], 2⟩,
    ⟨false, [7, 7, 7], 1⟩,
    ⟨true, [7, 7, 7], 1⟩,
  ]⟩,
  ⟨[1, 8], 6, [
    ⟨true, [1, 1, 1], 2⟩,
    ⟨true, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[2, 4], 2, [
    ⟨true, [2, 2, 4, 4], 1⟩,
  ]⟩,
  ⟨[2, 5], 30, [
    ⟨false, [2, 5, 5], 9⟩,
    ⟨true, [2, 5, 5], 15⟩,
    ⟨false, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 7], 6, [
    ⟨true, [7, 7, 7], 2⟩,
    ⟨true, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 8], 30, [
    ⟨false, [2, 2, 8], 9⟩,
    ⟨true, [2, 2, 8], 15⟩,
    ⟨false, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[4, 5], 6, [
    ⟨true, [4, 4, 4], 2⟩,
    ⟨true, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[4, 7], 6, [
    ⟨true, [4, 4, 4], 2⟩,
    ⟨false, [7, 7, 7], 1⟩,
    ⟨true, [7, 7, 7], 1⟩,
  ]⟩,
  ⟨[5, 8], 30, [
    ⟨false, [5, 8, 8], 9⟩,
    ⟨true, [5, 8, 8], 15⟩,
    ⟨false, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7, 8], 2, [
    ⟨true, [7, 7, 8, 8], 1⟩,
  ]⟩,
  ⟨[1, 4, 5], 6, [
    ⟨false, [4, 4, 4], 2⟩,
    ⟨true, [1, 1, 5, 5], 3⟩,
  ]⟩,
  ⟨[1, 4, 7], 6, [
    ⟨false, [1, 1, 1], 1⟩,
    ⟨true, [1, 1, 1], 1⟩,
    ⟨false, [4, 4, 4], 2⟩,
    ⟨true, [7, 7, 7], 2⟩,
  ]⟩,
  ⟨[1, 5, 8], 12, [
    ⟨false, [1, 1, 1], 4⟩,
    ⟨true, [5, 8, 8], 6⟩,
    ⟨false, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7, 8], 6, [
    ⟨false, [1, 1, 1], 2⟩,
    ⟨true, [7, 7, 8, 8], 3⟩,
  ]⟩,
  ⟨[2, 4, 5], 12, [
    ⟨true, [2, 5, 5], 6⟩,
    ⟨false, [4, 4, 4], 4⟩,
    ⟨false, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 4, 7], 6, [
    ⟨false, [7, 7, 7], 2⟩,
    ⟨true, [2, 2, 4, 4], 3⟩,
  ]⟩,
  ⟨[2, 5, 8], 6, [
    ⟨false, [2, 2, 8], 1⟩,
    ⟨true, [2, 2, 8], 1⟩,
    ⟨false, [2, 5, 5], 2⟩,
    ⟨true, [5, 8, 8], 2⟩,
  ]⟩,
  ⟨[2, 7, 8], 12, [
    ⟨true, [2, 2, 8], 6⟩,
    ⟨false, [7, 7, 7], 4⟩,
    ⟨false, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order9Target3Strip1_ok : stripOK 9 3 1 order9Target3Strip1 = true := by
  decide +kernel

/-- The word certificates at target 3 on strip 2. -/
def order9Target3Strip2 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[1], 3, [
    ⟨true, [1, 1, 1], 1⟩,
  ]⟩,
  ⟨[2], 6, [
    ⟨true, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[4], 3, [
    ⟨true, [4, 4, 4], 1⟩,
  ]⟩,
  ⟨[5], 6, [
    ⟨true, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7], 3, [
    ⟨true, [7, 7, 7], 1⟩,
  ]⟩,
  ⟨[8], 6, [
    ⟨true, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[1, 4], 6, [
    ⟨true, [1, 1, 1], 2⟩,
    ⟨false, [4, 4, 4], 1⟩,
    ⟨true, [4, 4, 4], 1⟩,
  ]⟩,
  ⟨[1, 5], 2, [
    ⟨true, [1, 1, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7], 6, [
    ⟨true, [1, 1, 1], 2⟩,
    ⟨false, [7, 7, 7], 1⟩,
    ⟨true, [7, 7, 7], 1⟩,
  ]⟩,
  ⟨[1, 8], 6, [
    ⟨true, [1, 1, 1], 2⟩,
    ⟨true, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[2, 4], 2, [
    ⟨true, [2, 2, 4, 4], 1⟩,
  ]⟩,
  ⟨[2, 5], 12, [
    ⟨true, [2, 5, 5], 6⟩,
    ⟨false, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 7], 6, [
    ⟨true, [7, 7, 7], 2⟩,
    ⟨true, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 8], 12, [
    ⟨true, [2, 2, 8], 6⟩,
    ⟨false, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[4, 5], 6, [
    ⟨true, [4, 4, 4], 2⟩,
    ⟨true, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[4, 7], 6, [
    ⟨true, [4, 4, 4], 2⟩,
    ⟨false, [7, 7, 7], 1⟩,
    ⟨true, [7, 7, 7], 1⟩,
  ]⟩,
  ⟨[5, 8], 12, [
    ⟨true, [5, 8, 8], 6⟩,
    ⟨false, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7, 8], 2, [
    ⟨true, [7, 7, 8, 8], 1⟩,
  ]⟩,
  ⟨[1, 4, 5], 6, [
    ⟨false, [4, 4, 4], 2⟩,
    ⟨true, [1, 1, 5, 5], 3⟩,
  ]⟩,
  ⟨[1, 4, 7], 6, [
    ⟨false, [1, 1, 1], 1⟩,
    ⟨true, [1, 1, 1], 1⟩,
    ⟨false, [4, 4, 4], 2⟩,
    ⟨true, [7, 7, 7], 2⟩,
  ]⟩,
  ⟨[1, 5, 8], 12, [
    ⟨false, [1, 1, 1], 4⟩,
    ⟨true, [5, 8, 8], 6⟩,
    ⟨false, [5, 5, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7, 8], 6, [
    ⟨false, [1, 1, 1], 2⟩,
    ⟨true, [7, 7, 8, 8], 3⟩,
  ]⟩,
  ⟨[2, 4, 5], 12, [
    ⟨true, [2, 5, 5], 6⟩,
    ⟨false, [4, 4, 4], 4⟩,
    ⟨false, [2, 2, 2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 4, 7], 6, [
    ⟨false, [7, 7, 7], 2⟩,
    ⟨true, [2, 2, 4, 4], 3⟩,
  ]⟩,
  ⟨[2, 5, 8], 6, [
    ⟨false, [2, 2, 8], 1⟩,
    ⟨true, [2, 2, 8], 1⟩,
    ⟨false, [2, 5, 5], 2⟩,
    ⟨true, [5, 8, 8], 2⟩,
  ]⟩,
  ⟨[2, 7, 8], 12, [
    ⟨true, [2, 2, 8], 6⟩,
    ⟨false, [7, 7, 7], 4⟩,
    ⟨false, [8, 8, 8, 8, 8, 8], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order9Target3Strip2_ok : stripOK 9 3 2 order9Target3Strip2 = true := by
  decide +kernel

end Erdos361.Certificates.Residues
