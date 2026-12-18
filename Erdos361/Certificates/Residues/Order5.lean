module

public import Erdos361.Certificates.Residues.Checker

/-! # Short-prefix certificates at residue order 5 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The word certificates at target 1 on strip 0. -/
def order5Target1Strip0 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[2], 3, [
    ⟨true, [2, 2, 2], 1⟩,
  ]⟩,
  ⟨[4], 4, [
    ⟨true, [4, 4, 4, 4], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order5Target1Strip0_ok : stripOK 5 1 0 order5Target1Strip0 = true := by
  decide +kernel

/-- The word certificates at target 1 on strip 1. -/
def order5Target1Strip1 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[2], 3, [
    ⟨true, [2, 2, 2], 1⟩,
  ]⟩,
  ⟨[4], 4, [
    ⟨true, [4, 4, 4, 4], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order5Target1Strip1_ok : stripOK 5 1 1 order5Target1Strip1 = true := by
  decide +kernel

/-- The word certificates at target 1 on strip 2. -/
def order5Target1Strip2 : List Cert := [
  ⟨[], 1, []⟩,
  ⟨[2], 3, [
    ⟨true, [2, 2, 2], 1⟩,
  ]⟩,
  ⟨[4], 4, [
    ⟨true, [4, 4, 4, 4], 1⟩,
  ]⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order5Target1Strip2_ok : stripOK 5 1 2 order5Target1Strip2 = true := by
  decide +kernel

end Erdos361.Certificates.Residues
