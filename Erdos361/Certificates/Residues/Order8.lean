module

public import Erdos361.Certificates.Residues.Checker

/-! # Short-prefix certificates at residue order 8 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The word certificates at target 2 on strip 0. -/
def order8Target2Strip0 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[3], 6, [
    ⟨true, [3, 3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[4], 1, []⟩,
  ⟨[6], 3, [
    ⟨true, [6, 6, 6], 1⟩,
  ]⟩,
  ⟨[7], 6, [
    ⟨true, [7, 7, 7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[3, 4], 2, [
    ⟨false, [3, 3, 4], 1⟩,
    ⟨true, [3, 3, 4], 1⟩,
  ]⟩,
  ⟨[3, 6], 2, [
    ⟨true, [3, 3, 6, 6], 1⟩,
  ]⟩,
  ⟨[4, 7], 2, [
    ⟨false, [4, 7, 7], 1⟩,
    ⟨true, [4, 7, 7], 1⟩,
  ]⟩,
  ⟨[6, 7], 2, [
    ⟨true, [6, 6, 7, 7], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order8Target2Strip0_ok : stripOK 8 2 0 order8Target2Strip0 = true := by
  decide +kernel

/-- The word certificates at target 2 on strip 1. -/
def order8Target2Strip1 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[3], 6, [
    ⟨true, [3, 3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[4], 1, []⟩,
  ⟨[6], 3, [
    ⟨true, [6, 6, 6], 1⟩,
  ]⟩,
  ⟨[7], 6, [
    ⟨true, [7, 7, 7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[3, 4], 2, [
    ⟨false, [3, 3, 4], 1⟩,
    ⟨true, [3, 3, 4], 1⟩,
  ]⟩,
  ⟨[3, 6], 2, [
    ⟨true, [3, 3, 6, 6], 1⟩,
  ]⟩,
  ⟨[4, 7], 2, [
    ⟨false, [4, 7, 7], 1⟩,
    ⟨true, [4, 7, 7], 1⟩,
  ]⟩,
  ⟨[6, 7], 2, [
    ⟨true, [6, 6, 7, 7], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order8Target2Strip1_ok : stripOK 8 2 1 order8Target2Strip1 = true := by
  decide +kernel

/-- The word certificates at target 2 on strip 2. -/
def order8Target2Strip2 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[3], 6, [
    ⟨true, [3, 3, 3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[4], 1, []⟩,
  ⟨[6], 3, [
    ⟨true, [6, 6, 6], 1⟩,
  ]⟩,
  ⟨[7], 6, [
    ⟨true, [7, 7, 7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[3, 4], 2, [
    ⟨false, [3, 3, 4], 1⟩,
    ⟨true, [3, 3, 4], 1⟩,
  ]⟩,
  ⟨[3, 6], 2, [
    ⟨true, [3, 3, 6, 6], 1⟩,
  ]⟩,
  ⟨[4, 7], 2, [
    ⟨false, [4, 7, 7], 1⟩,
    ⟨true, [4, 7, 7], 1⟩,
  ]⟩,
  ⟨[6, 7], 2, [
    ⟨true, [6, 6, 7, 7], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order8Target2Strip2_ok : stripOK 8 2 2 order8Target2Strip2 = true := by
  decide +kernel

/-- The word certificates at target 4 on strip 0. -/
def order8Target4Strip0 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[1], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
  ]⟩,
  ⟨[3], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5], 4, [
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7], 4, [
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[1, 5], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[3, 5], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[3, 7], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order8Target4Strip0_ok : stripOK 8 4 0 order8Target4Strip0 = true := by
  decide +kernel

/-- The word certificates at target 4 on strip 1. -/
def order8Target4Strip1 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[1], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
  ]⟩,
  ⟨[3], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5], 4, [
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7], 4, [
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[1, 5], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[3, 5], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[3, 7], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order8Target4Strip1_ok : stripOK 8 4 1 order8Target4Strip1 = true := by
  decide +kernel

/-- The word certificates at target 4 on strip 2. -/
def order8Target4Strip2 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[1], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
  ]⟩,
  ⟨[3], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
  ]⟩,
  ⟨[5], 4, [
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[7], 4, [
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[1, 5], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[1, 7], 4, [
    ⟨true, [1, 1, 1, 1], 1⟩,
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
  ⟨[3, 5], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [5, 5, 5, 5], 1⟩,
  ]⟩,
  ⟨[3, 7], 4, [
    ⟨true, [3, 3, 3, 3], 1⟩,
    ⟨true, [7, 7, 7, 7], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order8Target4Strip2_ok : stripOK 8 4 2 order8Target4Strip2 = true := by
  decide +kernel

end Erdos361.Certificates.Residues
