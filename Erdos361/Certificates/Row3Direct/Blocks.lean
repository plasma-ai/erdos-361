module

public import Erdos361.Certificates.Row3Direct.Branches9

/-!
# Blocks of the direct classes

The list of all cores of index 9 with their branches.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Direct

/-- The cores of index 9 with their branches, in the order of `Cert4A.Kernel.cores`. -/
def blocks9 : List Block := [block9_00, block9_01, block9_02, block9_03, block9_04, block9_05,
    block9_06, block9_07]

/-- Every branch of index 9 passes. -/
theorem blocks9_ok : blocks9.all (blockOK 9 3) = true := by
  simp only [blocks9, List.all_cons, List.all_nil, block9_00_ok, block9_01_ok, block9_02_ok,
    block9_03_ok, block9_04_ok, block9_05_ok, block9_06_ok, block9_07_ok, Bool.and_true]

/-- The cores of index 9 are those of `Cert4A.Kernel.cores`. -/
theorem blocks9_cores : blocks9.map Block.core = Cert4A.Kernel.cores 9 3 := by
  decide +kernel
end Erdos361.Certificates.Row3Direct
