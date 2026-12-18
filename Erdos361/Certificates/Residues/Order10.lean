module

public import Erdos361.Certificates.Residues.Checker

/-! # Short-prefix certificates at residue order 10 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The word certificates at target 2 on strip 2. -/
def order10Target2Strip2 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[3], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[4], 3, [
    ⟨true, [4, 4, 4], 1⟩,
  ]⟩,
  ⟨[5], 1, []⟩,
  ⟨[7], 6, [
    ⟨true, [7, 7, 7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[8], 4, [
    ⟨true, [8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[9], 8, [
    ⟨true, [9, 9, 9, 9, 9, 9, 9, 9], 1⟩,
  ]⟩,
  ⟨[3, 4], 12, [
    ⟨true, [4, 4, 4], 4⟩,
    ⟨false, [3, 3, 3, 3], 1⟩,
    ⟨true, [3, 3, 3, 3], 2⟩,
  ]⟩,
  ⟨[3, 5], 4, [
    ⟨true, [3, 3, 3, 3, 5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[3, 7], 12, [
    ⟨true, [3, 3, 3, 3], 3⟩,
    ⟨true, [7, 7, 7, 7, 7, 7], 2⟩,
  ]⟩,
  ⟨[3, 8], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[4, 5], 3, [
    ⟨true, [4, 4, 4, 5, 5], 1⟩,
  ]⟩,
  ⟨[4, 7], 2, [
    ⟨true, [4, 4, 7, 7], 1⟩,
  ]⟩,
  ⟨[4, 9], 6, [
    ⟨false, [4, 4, 4], 1⟩,
    ⟨true, [4, 9, 9], 3⟩,
  ]⟩,
  ⟨[5, 8], 4, [
    ⟨true, [5, 5, 5, 5, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[5, 9], 3, [
    ⟨true, [5, 9, 9, 9], 1⟩,
  ]⟩,
  ⟨[7, 8], 8, [
    ⟨true, [7, 7, 8], 4⟩,
    ⟨false, [8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[7, 9], 2, [
    ⟨true, [7, 7, 9, 9], 1⟩,
  ]⟩,
  ⟨[8, 9], 16, [
    ⟨true, [8, 8, 8, 9, 9], 5⟩,
    ⟨true, [8, 9, 9, 9, 9, 9, 9], 1⟩,
  ]⟩,
  ⟨[3, 4, 5], 2, [
    ⟨false, [3, 4, 5], 1⟩,
    ⟨true, [3, 4, 5], 1⟩,
  ]⟩,
  ⟨[3, 4, 7], 4, [
    ⟨false, [3, 3, 3, 3], 1⟩,
    ⟨true, [4, 4, 7, 7], 2⟩,
  ]⟩,
  ⟨[3, 5, 8], 6, [
    ⟨true, [3, 3, 3, 5, 8], 2⟩,
    ⟨true, [5, 5, 8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[3, 7, 8], 8, [
    ⟨true, [7, 7, 8], 4⟩,
    ⟨false, [3, 3, 3, 3], 2⟩,
    ⟨false, [8, 8, 8, 8], 1⟩,
  ]⟩,
  ⟨[4, 5, 9], 24, [
    ⟨false, [4, 4, 4], 4⟩,
    ⟨true, [4, 9, 9], 3⟩,
    ⟨true, [4, 4, 4, 5, 5], 3⟩,
    ⟨true, [5, 5, 5, 9, 9, 9], 6⟩,
  ]⟩,
  ⟨[4, 7, 9], 6, [
    ⟨false, [4, 9, 9], 2⟩,
    ⟨true, [4, 4, 7, 7], 2⟩,
    ⟨true, [7, 7, 9, 9], 1⟩,
  ]⟩,
  ⟨[5, 8, 9], 2, [
    ⟨false, [5, 8, 9], 1⟩,
    ⟨true, [5, 8, 9], 1⟩,
  ]⟩,
  ⟨[7, 8, 9], 4, [
    ⟨false, [7, 7, 9, 9], 1⟩,
    ⟨true, [7, 8, 8, 9], 2⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order10Target2Strip2_ok : stripOK 10 2 2 order10Target2Strip2 = true := by
  decide +kernel

end Erdos361.Certificates.Residues
