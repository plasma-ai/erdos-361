module

public import Erdos361.Certificates.A1Direct.Branches9
public import Erdos361.Certificates.A1Direct.Branches13

/-!
# Blocks of the direct classes

The lists of all cores of the two indices with their branches.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.A1Direct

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

/-- The cores of index 13 with their branches, in the order of `Cert4A.Kernel.cores`. -/
def blocks13 : List Block := [block13_00, block13_01, block13_02, block13_03, block13_04,
    block13_05, block13_06, block13_07, block13_08, block13_09, block13_10, block13_11, block13_12,
    block13_13, block13_14, block13_15, block13_16, block13_17, block13_18, block13_19, block13_20,
    block13_21, block13_22, block13_23, block13_24, block13_25, block13_26, block13_27, block13_28,
    block13_29, block13_30, block13_31]

/-- Every branch of index 13 passes. -/
theorem blocks13_ok : blocks13.all (blockOK 13 12) = true := by
  simp only [blocks13, List.all_cons, List.all_nil, block13_00_ok, block13_01_ok, block13_02_ok,
    block13_03_ok, block13_04_ok, block13_05_ok, block13_06_ok, block13_07_ok, block13_08_ok,
    block13_09_ok, block13_10_ok, block13_11_ok, block13_12_ok, block13_13_ok, block13_14_ok,
    block13_15_ok, block13_16_ok, block13_17_ok, block13_18_ok, block13_19_ok, block13_20_ok,
    block13_21_ok, block13_22_ok, block13_23_ok, block13_24_ok, block13_25_ok, block13_26_ok,
    block13_27_ok, block13_28_ok, block13_29_ok, block13_30_ok, block13_31_ok, Bool.and_true]

/-- The cores of index 13 are those of `Cert4A.Kernel.cores`. -/
theorem blocks13_cores : blocks13.map Block.core = Cert4A.Kernel.cores 13 12 := by
  decide +kernel
end Erdos361.Certificates.A1Direct
