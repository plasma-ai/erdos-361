module

public import Erdos361.Certificates.Row24CapOrders.CellA9
public import Erdos361.Certificates.Row24CapOrders.CellA11
public import Erdos361.Certificates.Row24CapOrders.CellA13A
public import Erdos361.Certificates.Row24CapOrders.CellA13B
public import Erdos361.Certificates.Row24CapOrders.CellB9
public import Erdos361.Certificates.Row24CapOrders.CellB11
public import Erdos361.Certificates.Row24CapOrders.CellB13A
public import Erdos361.Certificates.Row24CapOrders.CellB13B
public import Erdos361.Certificates.Row24CapOrders.CellC9
public import Erdos361.Certificates.Row24CapOrders.CellC11
public import Erdos361.Certificates.Row24CapOrders.CellC13A
public import Erdos361.Certificates.Row24CapOrders.CellC13B

/-!
# Blocks of the row 24 pair cap

The lists of all cores of the three indices with their branches, at each cell.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

/-- The cores of cell A, index 9 with their branches, in the order of `Kernel.cores`. -/
def blocksA9 : List Block := [blockA9_00, blockA9_01, blockA9_02, blockA9_03, blockA9_04,
    blockA9_05, blockA9_06, blockA9_07]

/-- Every branch of cell A, index 9 passes. -/
theorem blocksA9_ok : blocksA9.all (blockOK 9 3 pointA0 pointA1) = true := by
  simp only [blocksA9, List.all_cons, List.all_nil, blockA9_00_ok, blockA9_01_ok, blockA9_02_ok,
    blockA9_03_ok, blockA9_04_ok, blockA9_05_ok, blockA9_06_ok, blockA9_07_ok, Bool.and_true]

/-- The cores of cell A, index 9 are those of `Kernel.cores`. -/
theorem blocksA9_cores : blocksA9.map Block.core = Kernel.cores 9 3 := by
  decide +kernel

/-- The cores of cell A, index 11 with their branches, in the order of `Kernel.cores`. -/
def blocksA11 : List Block := [blockA11_00, blockA11_01, blockA11_02, blockA11_03, blockA11_04,
    blockA11_05, blockA11_06, blockA11_07, blockA11_08, blockA11_09, blockA11_10, blockA11_11,
    blockA11_12, blockA11_13, blockA11_14, blockA11_15]

/-- Every branch of cell A, index 11 passes. -/
theorem blocksA11_ok : blocksA11.all (blockOK 11 10 pointA0 pointA1) = true := by
  simp only [blocksA11, List.all_cons, List.all_nil, blockA11_00_ok, blockA11_01_ok, blockA11_02_ok,
    blockA11_03_ok, blockA11_04_ok, blockA11_05_ok, blockA11_06_ok, blockA11_07_ok, blockA11_08_ok,
    blockA11_09_ok, blockA11_10_ok, blockA11_11_ok, blockA11_12_ok, blockA11_13_ok, blockA11_14_ok,
    blockA11_15_ok, Bool.and_true]

/-- The cores of cell A, index 11 are those of `Kernel.cores`. -/
theorem blocksA11_cores : blocksA11.map Block.core = Kernel.cores 11 10 := by
  decide +kernel

/-- The cores of cell A, index 13 with their branches, in the order of `Kernel.cores`. -/
def blocksA13 : List Block := [blockA13_00, blockA13_01, blockA13_02, blockA13_03, blockA13_04,
    blockA13_05, blockA13_06, blockA13_07, blockA13_08, blockA13_09, blockA13_10, blockA13_11,
    blockA13_12, blockA13_13, blockA13_14, blockA13_15, blockA13_16, blockA13_17, blockA13_18,
    blockA13_19, blockA13_20, blockA13_21, blockA13_22, blockA13_23, blockA13_24, blockA13_25,
    blockA13_26, blockA13_27, blockA13_28, blockA13_29, blockA13_30, blockA13_31]

/-- Every branch of cell A, index 13 passes. -/
theorem blocksA13_ok : blocksA13.all (blockOK 13 12 pointA0 pointA1) = true := by
  simp only [blocksA13, List.all_cons, List.all_nil, blockA13_00_ok, blockA13_01_ok, blockA13_02_ok,
    blockA13_03_ok, blockA13_04_ok, blockA13_05_ok, blockA13_06_ok, blockA13_07_ok, blockA13_08_ok,
    blockA13_09_ok, blockA13_10_ok, blockA13_11_ok, blockA13_12_ok, blockA13_13_ok, blockA13_14_ok,
    blockA13_15_ok, blockA13_16_ok, blockA13_17_ok, blockA13_18_ok, blockA13_19_ok, blockA13_20_ok,
    blockA13_21_ok, blockA13_22_ok, blockA13_23_ok, blockA13_24_ok, blockA13_25_ok, blockA13_26_ok,
    blockA13_27_ok, blockA13_28_ok, blockA13_29_ok, blockA13_30_ok, blockA13_31_ok, Bool.and_true]

/-- The cores of cell A, index 13 are those of `Kernel.cores`. -/
theorem blocksA13_cores : blocksA13.map Block.core = Kernel.cores 13 12 := by
  decide +kernel

/-- The cores of cell B, index 9 with their branches, in the order of `Kernel.cores`. -/
def blocksB9 : List Block := [blockB9_00, blockB9_01, blockB9_02, blockB9_03, blockB9_04,
    blockB9_05, blockB9_06, blockB9_07]

/-- Every branch of cell B, index 9 passes. -/
theorem blocksB9_ok : blocksB9.all (blockOK 9 3 pointB0 pointB1) = true := by
  simp only [blocksB9, List.all_cons, List.all_nil, blockB9_00_ok, blockB9_01_ok, blockB9_02_ok,
    blockB9_03_ok, blockB9_04_ok, blockB9_05_ok, blockB9_06_ok, blockB9_07_ok, Bool.and_true]

/-- The cores of cell B, index 9 are those of `Kernel.cores`. -/
theorem blocksB9_cores : blocksB9.map Block.core = Kernel.cores 9 3 := by
  decide +kernel

/-- The cores of cell B, index 11 with their branches, in the order of `Kernel.cores`. -/
def blocksB11 : List Block := [blockB11_00, blockB11_01, blockB11_02, blockB11_03, blockB11_04,
    blockB11_05, blockB11_06, blockB11_07, blockB11_08, blockB11_09, blockB11_10, blockB11_11,
    blockB11_12, blockB11_13, blockB11_14, blockB11_15]

/-- Every branch of cell B, index 11 passes. -/
theorem blocksB11_ok : blocksB11.all (blockOK 11 10 pointB0 pointB1) = true := by
  simp only [blocksB11, List.all_cons, List.all_nil, blockB11_00_ok, blockB11_01_ok, blockB11_02_ok,
    blockB11_03_ok, blockB11_04_ok, blockB11_05_ok, blockB11_06_ok, blockB11_07_ok, blockB11_08_ok,
    blockB11_09_ok, blockB11_10_ok, blockB11_11_ok, blockB11_12_ok, blockB11_13_ok, blockB11_14_ok,
    blockB11_15_ok, Bool.and_true]

/-- The cores of cell B, index 11 are those of `Kernel.cores`. -/
theorem blocksB11_cores : blocksB11.map Block.core = Kernel.cores 11 10 := by
  decide +kernel

/-- The cores of cell B, index 13 with their branches, in the order of `Kernel.cores`. -/
def blocksB13 : List Block := [blockB13_00, blockB13_01, blockB13_02, blockB13_03, blockB13_04,
    blockB13_05, blockB13_06, blockB13_07, blockB13_08, blockB13_09, blockB13_10, blockB13_11,
    blockB13_12, blockB13_13, blockB13_14, blockB13_15, blockB13_16, blockB13_17, blockB13_18,
    blockB13_19, blockB13_20, blockB13_21, blockB13_22, blockB13_23, blockB13_24, blockB13_25,
    blockB13_26, blockB13_27, blockB13_28, blockB13_29, blockB13_30, blockB13_31]

/-- Every branch of cell B, index 13 passes. -/
theorem blocksB13_ok : blocksB13.all (blockOK 13 12 pointB0 pointB1) = true := by
  simp only [blocksB13, List.all_cons, List.all_nil, blockB13_00_ok, blockB13_01_ok, blockB13_02_ok,
    blockB13_03_ok, blockB13_04_ok, blockB13_05_ok, blockB13_06_ok, blockB13_07_ok, blockB13_08_ok,
    blockB13_09_ok, blockB13_10_ok, blockB13_11_ok, blockB13_12_ok, blockB13_13_ok, blockB13_14_ok,
    blockB13_15_ok, blockB13_16_ok, blockB13_17_ok, blockB13_18_ok, blockB13_19_ok, blockB13_20_ok,
    blockB13_21_ok, blockB13_22_ok, blockB13_23_ok, blockB13_24_ok, blockB13_25_ok, blockB13_26_ok,
    blockB13_27_ok, blockB13_28_ok, blockB13_29_ok, blockB13_30_ok, blockB13_31_ok, Bool.and_true]

/-- The cores of cell B, index 13 are those of `Kernel.cores`. -/
theorem blocksB13_cores : blocksB13.map Block.core = Kernel.cores 13 12 := by
  decide +kernel

/-- The cores of cell C, index 9 with their branches, in the order of `Kernel.cores`. -/
def blocksC9 : List Block := [blockC9_00, blockC9_01, blockC9_02, blockC9_03, blockC9_04,
    blockC9_05, blockC9_06, blockC9_07]

/-- Every branch of cell C, index 9 passes. -/
theorem blocksC9_ok : blocksC9.all (blockOK 9 3 pointC0 pointC1) = true := by
  simp only [blocksC9, List.all_cons, List.all_nil, blockC9_00_ok, blockC9_01_ok, blockC9_02_ok,
    blockC9_03_ok, blockC9_04_ok, blockC9_05_ok, blockC9_06_ok, blockC9_07_ok, Bool.and_true]

/-- The cores of cell C, index 9 are those of `Kernel.cores`. -/
theorem blocksC9_cores : blocksC9.map Block.core = Kernel.cores 9 3 := by
  decide +kernel

/-- The cores of cell C, index 11 with their branches, in the order of `Kernel.cores`. -/
def blocksC11 : List Block := [blockC11_00, blockC11_01, blockC11_02, blockC11_03, blockC11_04,
    blockC11_05, blockC11_06, blockC11_07, blockC11_08, blockC11_09, blockC11_10, blockC11_11,
    blockC11_12, blockC11_13, blockC11_14, blockC11_15]

/-- Every branch of cell C, index 11 passes. -/
theorem blocksC11_ok : blocksC11.all (blockOK 11 10 pointC0 pointC1) = true := by
  simp only [blocksC11, List.all_cons, List.all_nil, blockC11_00_ok, blockC11_01_ok, blockC11_02_ok,
    blockC11_03_ok, blockC11_04_ok, blockC11_05_ok, blockC11_06_ok, blockC11_07_ok, blockC11_08_ok,
    blockC11_09_ok, blockC11_10_ok, blockC11_11_ok, blockC11_12_ok, blockC11_13_ok, blockC11_14_ok,
    blockC11_15_ok, Bool.and_true]

/-- The cores of cell C, index 11 are those of `Kernel.cores`. -/
theorem blocksC11_cores : blocksC11.map Block.core = Kernel.cores 11 10 := by
  decide +kernel

/-- The cores of cell C, index 13 with their branches, in the order of `Kernel.cores`. -/
def blocksC13 : List Block := [blockC13_00, blockC13_01, blockC13_02, blockC13_03, blockC13_04,
    blockC13_05, blockC13_06, blockC13_07, blockC13_08, blockC13_09, blockC13_10, blockC13_11,
    blockC13_12, blockC13_13, blockC13_14, blockC13_15, blockC13_16, blockC13_17, blockC13_18,
    blockC13_19, blockC13_20, blockC13_21, blockC13_22, blockC13_23, blockC13_24, blockC13_25,
    blockC13_26, blockC13_27, blockC13_28, blockC13_29, blockC13_30, blockC13_31]

/-- Every branch of cell C, index 13 passes. -/
theorem blocksC13_ok : blocksC13.all (blockOK 13 12 pointC0 pointC1) = true := by
  simp only [blocksC13, List.all_cons, List.all_nil, blockC13_00_ok, blockC13_01_ok, blockC13_02_ok,
    blockC13_03_ok, blockC13_04_ok, blockC13_05_ok, blockC13_06_ok, blockC13_07_ok, blockC13_08_ok,
    blockC13_09_ok, blockC13_10_ok, blockC13_11_ok, blockC13_12_ok, blockC13_13_ok, blockC13_14_ok,
    blockC13_15_ok, blockC13_16_ok, blockC13_17_ok, blockC13_18_ok, blockC13_19_ok, blockC13_20_ok,
    blockC13_21_ok, blockC13_22_ok, blockC13_23_ok, blockC13_24_ok, blockC13_25_ok, blockC13_26_ok,
    blockC13_27_ok, blockC13_28_ok, blockC13_29_ok, blockC13_30_ok, blockC13_31_ok, Bool.and_true]

/-- The cores of cell C, index 13 are those of `Kernel.cores`. -/
theorem blocksC13_cores : blocksC13.map Block.core = Kernel.cores 13 12 := by
  decide +kernel

end Erdos361.Certificates.Row24CapOrders
