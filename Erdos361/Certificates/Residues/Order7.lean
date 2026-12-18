module

public import Erdos361.Certificates.Residues.Checker

/-! # Short-prefix certificates at residue order 7 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The word certificates at target 1 on strip 0. -/
def order7Target1Strip0 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[2], 4, [
    ⟨true, [2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[3], 5, [
    ⟨true, [3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5], 3, [
    ⟨true, [5, 5, 5], 1⟩,
  ]⟩,
  ⟨[6], 6, [
    ⟨true, [6, 6, 6, 6, 6, 6], 1⟩,
  ]⟩,
  ⟨[2, 3], 8, [
    ⟨true, [2, 3, 3], 4⟩,
    ⟨false, [2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 5], 12, [
    ⟨true, [5, 5, 5], 4⟩,
    ⟨false, [2, 2, 2, 2], 1⟩,
    ⟨true, [2, 2, 2, 2], 2⟩,
  ]⟩,
  ⟨[3, 6], 10, [
    ⟨true, [3, 6, 6], 5⟩,
    ⟨false, [3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5, 6], 6, [
    ⟨true, [5, 5, 5], 2⟩,
    ⟨true, [6, 6, 6, 6, 6, 6], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order7Target1Strip0_ok : stripOK 7 1 0 order7Target1Strip0 = true := by
  decide +kernel

/-- The word certificates at target 1 on strip 1. -/
def order7Target1Strip1 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[2], 4, [
    ⟨true, [2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[3], 5, [
    ⟨true, [3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5], 3, [
    ⟨true, [5, 5, 5], 1⟩,
  ]⟩,
  ⟨[6], 6, [
    ⟨true, [6, 6, 6, 6, 6, 6], 1⟩,
  ]⟩,
  ⟨[2, 3], 8, [
    ⟨true, [2, 3, 3], 4⟩,
    ⟨false, [2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 5], 12, [
    ⟨true, [5, 5, 5], 4⟩,
    ⟨false, [2, 2, 2, 2], 1⟩,
    ⟨true, [2, 2, 2, 2], 2⟩,
  ]⟩,
  ⟨[3, 6], 10, [
    ⟨true, [3, 6, 6], 5⟩,
    ⟨false, [3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5, 6], 6, [
    ⟨true, [5, 5, 5], 2⟩,
    ⟨true, [6, 6, 6, 6, 6, 6], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order7Target1Strip1_ok : stripOK 7 1 1 order7Target1Strip1 = true := by
  decide +kernel

/-- The word certificates at target 1 on strip 2. -/
def order7Target1Strip2 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[2], 4, [
    ⟨true, [2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[3], 5, [
    ⟨true, [3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5], 3, [
    ⟨true, [5, 5, 5], 1⟩,
  ]⟩,
  ⟨[6], 6, [
    ⟨true, [6, 6, 6, 6, 6, 6], 1⟩,
  ]⟩,
  ⟨[2, 3], 8, [
    ⟨true, [2, 3, 3], 4⟩,
    ⟨false, [2, 2, 2, 2], 1⟩,
  ]⟩,
  ⟨[2, 5], 12, [
    ⟨true, [5, 5, 5], 4⟩,
    ⟨false, [2, 2, 2, 2], 1⟩,
    ⟨true, [2, 2, 2, 2], 2⟩,
  ]⟩,
  ⟨[3, 6], 10, [
    ⟨true, [3, 6, 6], 5⟩,
    ⟨false, [3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5, 6], 6, [
    ⟨true, [5, 5, 5], 2⟩,
    ⟨true, [6, 6, 6, 6, 6, 6], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order7Target1Strip2_ok : stripOK 7 1 2 order7Target1Strip2 = true := by
  decide +kernel

end Erdos361.Certificates.Residues
