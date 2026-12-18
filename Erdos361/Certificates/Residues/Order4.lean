module

public import Erdos361.Certificates.Residues.Checker

/-! # Short-prefix certificates at residue order 4 -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- The word certificates at target 2 on strip 0. -/
def order4Target2Strip0 : List Cert := [
  ⟨[], 1, []⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order4Target2Strip0_ok : stripOK 4 2 0 order4Target2Strip0 = true := by
  decide +kernel

/-- The word certificates at target 2 on strip 1. -/
def order4Target2Strip1 : List Cert := [
  ⟨[], 1, []⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order4Target2Strip1_ok : stripOK 4 2 1 order4Target2Strip1 = true := by
  decide +kernel

/-- The word certificates at target 2 on strip 2. -/
def order4Target2Strip2 : List Cert := [
  ⟨[], 1, []⟩,
]

set_option maxRecDepth 4096 in
/-- The checked levels and duals cover this target and cutoff strip. -/
theorem order4Target2Strip2_ok : stripOK 4 2 2 order4Target2Strip2 = true := by
  decide +kernel

end Erdos361.Certificates.Residues
