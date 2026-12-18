module

public import Erdos361.Certificates.Row6Mid.Data01
public import Erdos361.Certificates.Row6Mid.Data02
public import Erdos361.Certificates.Row6Mid.Data03
public import Erdos361.Certificates.Row6Mid.Data04
public import Erdos361.Certificates.Row6Mid.Data05
public import Erdos361.Certificates.Row6Mid.Data06
public import Erdos361.Certificates.Row6Mid.Data07
public import Erdos361.Certificates.Row6Mid.Data08
public import Erdos361.Certificates.Row6Mid.Data09
public import Erdos361.Certificates.Row6Mid.Data10
public import Erdos361.Certificates.Row6Mid.Data11

/-! # The tilings of the row 6 mid-range cells

Each tiling covers one closed range in one branch of the case split on saturated triples.

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Mid

open T7Phase (Group)

/-- The cells of the tiling `g1` of `[3/56, 1/18]`. -/
def tiling_g1 : List (Group × Cell) :=
  [
    (group_g1_00, cell_g1_00), (group_g1_01, cell_g1_01), (group_g1_02, cell_g1_02),
    (group_g1_03, cell_g1_03), (group_g1_04, cell_g1_04), (group_g1_05, cell_g1_05),
    (group_g1_06, cell_g1_06), (group_g1_07, cell_g1_07), (group_g1_08, cell_g1_08),
    (group_g1_09, cell_g1_09), (group_g1_10, cell_g1_10), (group_g1_11, cell_g1_11),
    (group_g1_12, cell_g1_12)]

/-- The tiling `g1` passes and covers `[3/56, 1/18]`. -/
theorem tiling_g1_ok :
    Tiling ⟨3, 55⟩ ⟨1, 17⟩ none none tiling_g1 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g1
  exact List.forall_mem_cons.2 ⟨⟨group_g1_00_ok, cell_g1_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_01_ok, cell_g1_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_02_ok, cell_g1_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_03_ok, cell_g1_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_04_ok, cell_g1_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_05_ok, cell_g1_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_06_ok, cell_g1_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_07_ok, cell_g1_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_08_ok, cell_g1_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_09_ok, cell_g1_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_10_ok, cell_g1_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_11_ok, cell_g1_11_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g1_12_ok, cell_g1_12_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The cells of the tiling `g2` of `[3/49, 4/63]`. -/
def tiling_g2 : List (Group × Cell) :=
  [
    (group_g2_00, cell_g2_00), (group_g2_01, cell_g2_01), (group_g2_02, cell_g2_02),
    (group_g2_03, cell_g2_03), (group_g2_04, cell_g2_04), (group_g2_05, cell_g2_05),
    (group_g2_06, cell_g2_06), (group_g2_07, cell_g2_07), (group_g2_08, cell_g2_08),
    (group_g2_09, cell_g2_09), (group_g2_10, cell_g2_10), (group_g2_11, cell_g2_11),
    (group_g2_12, cell_g2_12), (group_g2_13, cell_g2_13), (group_g2_14, cell_g2_14),
    (group_g2_15, cell_g2_15), (group_g2_16, cell_g2_16), (group_g2_17, cell_g2_17),
    (group_g2_18, cell_g2_18), (group_g2_19, cell_g2_19), (group_g2_20, cell_g2_20),
    (group_g2_21, cell_g2_21), (group_g2_22, cell_g2_22)]

/-- The tiling `g2` passes and covers `[3/49, 4/63]`. -/
theorem tiling_g2_ok :
    Tiling ⟨3, 48⟩ ⟨4, 62⟩ none none tiling_g2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g2
  exact List.forall_mem_cons.2 ⟨⟨group_g2_00_ok, cell_g2_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_01_ok, cell_g2_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_02_ok, cell_g2_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_03_ok, cell_g2_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_04_ok, cell_g2_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_05_ok, cell_g2_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_06_ok, cell_g2_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_07_ok, cell_g2_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_08_ok, cell_g2_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_09_ok, cell_g2_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_10_ok, cell_g2_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_11_ok, cell_g2_11_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_12_ok, cell_g2_12_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_13_ok, cell_g2_13_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_14_ok, cell_g2_14_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_15_ok, cell_g2_15_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_16_ok, cell_g2_16_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_17_ok, cell_g2_17_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_18_ok, cell_g2_18_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_19_ok, cell_g2_19_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_20_ok, cell_g2_20_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_21_ok, cell_g2_21_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g2_22_ok, cell_g2_22_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The cells of the tiling `g3` of `[2/27, 149/2000]`. -/
def tiling_g3 : List (Group × Cell) :=
  [
    (group_g3_00, cell_g3_00), (group_g3_01, cell_g3_01), (group_g3_02, cell_g3_02),
    (group_g3_03, cell_g3_03), (group_g3_04, cell_g3_04)]

/-- The tiling `g3` passes and covers `[2/27, 149/2000]`. -/
theorem tiling_g3_ok :
    Tiling ⟨2, 26⟩ ⟨149, 1999⟩ none none tiling_g3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g3
  exact List.forall_mem_cons.2 ⟨⟨group_g3_00_ok, cell_g3_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3_01_ok, cell_g3_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3_02_ok, cell_g3_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3_03_ok, cell_g3_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3_04_ok, cell_g3_04_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩

/-- The cells of the tiling `g3t4` of `[149/2000, 19/252]`. -/
def tiling_g3t4 : List (Group × Cell) :=
  [
    (group_g3t4_00, cell_g3t4_00), (group_g3t4_01, cell_g3t4_01), (group_g3t4_02, cell_g3t4_02),
    (group_g3t4_03, cell_g3t4_03), (group_g3t4_04, cell_g3t4_04)]

/-- The tiling `g3t4` passes and covers `[149/2000, 19/252]`. -/
theorem tiling_g3t4_ok :
    Tiling ⟨149, 1999⟩ ⟨19, 251⟩ (some 4) none tiling_g3t4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g3t4
  exact List.forall_mem_cons.2 ⟨⟨group_g3t4_00_ok, cell_g3t4_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3t4_01_ok, cell_g3t4_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3t4_02_ok, cell_g3t4_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3t4_03_ok, cell_g3t4_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3t4_04_ok, cell_g3t4_04_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩

/-- The cells of the tiling `g3d4` of `[149/2000, 19/252]`. -/
def tiling_g3d4 : List (Group × Cell) :=
  [
    (group_g3d4_00, cell_g3d4_00), (group_g3d4_01, cell_g3d4_01), (group_g3d4_02, cell_g3d4_02),
    (group_g3d4_03, cell_g3d4_03)]

/-- The tiling `g3d4` passes and covers `[149/2000, 19/252]`. -/
theorem tiling_g3d4_ok :
    Tiling ⟨149, 1999⟩ ⟨19, 251⟩ none (some 4) tiling_g3d4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g3d4
  exact List.forall_mem_cons.2 ⟨⟨group_g3d4_00_ok, cell_g3d4_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3d4_01_ok, cell_g3d4_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3d4_02_ok, cell_g3d4_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g3d4_03_ok, cell_g3d4_03_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩

/-- The cells of the tiling `g4t4` of `[23/294, 783/10000]`. -/
def tiling_g4t4 : List (Group × Cell) :=
  [(group_g4t4_00, cell_g4t4_00)]

/-- The tiling `g4t4` passes and covers `[23/294, 783/10000]`. -/
theorem tiling_g4t4_ok :
    Tiling ⟨23, 293⟩ ⟨783, 9999⟩ (some 4) none tiling_g4t4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g4t4
  exact List.forall_mem_cons.2 ⟨⟨group_g4t4_00_ok, cell_g4t4_00_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩

/-- The cells of the tiling `g4d4` of `[23/294, 783/10000]`. -/
def tiling_g4d4 : List (Group × Cell) :=
  [(group_g4d4_00, cell_g4d4_00)]

/-- The tiling `g4d4` passes and covers `[23/294, 783/10000]`. -/
theorem tiling_g4d4_ok :
    Tiling ⟨23, 293⟩ ⟨783, 9999⟩ none (some 4) tiling_g4d4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g4d4
  exact List.forall_mem_cons.2 ⟨⟨group_g4d4_00_ok, cell_g4d4_00_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩

/-- The cells of the tiling `g5t3` of `[3/35, 19/210]`. -/
def tiling_g5t3 : List (Group × Cell) :=
  [
    (group_g5t3_00, cell_g5t3_00), (group_g5t3_01, cell_g5t3_01), (group_g5t3_02, cell_g5t3_02),
    (group_g5t3_03, cell_g5t3_03), (group_g5t3_04, cell_g5t3_04), (group_g5t3_05, cell_g5t3_05),
    (group_g5t3_06, cell_g5t3_06), (group_g5t3_07, cell_g5t3_07), (group_g5t3_08, cell_g5t3_08),
    (group_g5t3_09, cell_g5t3_09), (group_g5t3_10, cell_g5t3_10)]

/-- The tiling `g5t3` passes and covers `[3/35, 19/210]`. -/
theorem tiling_g5t3_ok :
    Tiling ⟨3, 34⟩ ⟨19, 209⟩ (some 3) none tiling_g5t3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g5t3
  exact List.forall_mem_cons.2 ⟨⟨group_g5t3_00_ok, cell_g5t3_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_01_ok, cell_g5t3_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_02_ok, cell_g5t3_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_03_ok, cell_g5t3_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_04_ok, cell_g5t3_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_05_ok, cell_g5t3_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_06_ok, cell_g5t3_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_07_ok, cell_g5t3_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_08_ok, cell_g5t3_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_09_ok, cell_g5t3_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5t3_10_ok, cell_g5t3_10_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The cells of the tiling `g5d3` of `[3/35, 19/210]`. -/
def tiling_g5d3 : List (Group × Cell) :=
  [
    (group_g5d3_00, cell_g5d3_00), (group_g5d3_01, cell_g5d3_01), (group_g5d3_02, cell_g5d3_02),
    (group_g5d3_03, cell_g5d3_03), (group_g5d3_04, cell_g5d3_04), (group_g5d3_05, cell_g5d3_05),
    (group_g5d3_06, cell_g5d3_06), (group_g5d3_07, cell_g5d3_07), (group_g5d3_08, cell_g5d3_08),
    (group_g5d3_09, cell_g5d3_09), (group_g5d3_10, cell_g5d3_10)]

/-- The tiling `g5d3` passes and covers `[3/35, 19/210]`. -/
theorem tiling_g5d3_ok :
    Tiling ⟨3, 34⟩ ⟨19, 209⟩ none (some 3) tiling_g5d3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g5d3
  exact List.forall_mem_cons.2 ⟨⟨group_g5d3_00_ok, cell_g5d3_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_01_ok, cell_g5d3_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_02_ok, cell_g5d3_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_03_ok, cell_g5d3_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_04_ok, cell_g5d3_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_05_ok, cell_g5d3_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_06_ok, cell_g5d3_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_07_ok, cell_g5d3_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_08_ok, cell_g5d3_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_09_ok, cell_g5d3_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g5d3_10_ok, cell_g5d3_10_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The cells of the tiling `g6t3` of `[23/252, 4633/50000]`. -/
def tiling_g6t3 : List (Group × Cell) :=
  [
    (group_g6t3_00, cell_g6t3_00), (group_g6t3_01, cell_g6t3_01), (group_g6t3_02, cell_g6t3_02)]

/-- The tiling `g6t3` passes and covers `[23/252, 4633/50000]`. -/
theorem tiling_g6t3_ok :
    Tiling ⟨23, 251⟩ ⟨4633, 49999⟩ (some 3) none tiling_g6t3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g6t3
  exact List.forall_mem_cons.2 ⟨⟨group_g6t3_00_ok, cell_g6t3_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g6t3_01_ok, cell_g6t3_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g6t3_02_ok, cell_g6t3_02_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩

/-- The cells of the tiling `g6d3` of `[23/252, 463/5000]`. -/
def tiling_g6d3 : List (Group × Cell) :=
  [
    (group_g6d3_00, cell_g6d3_00), (group_g6d3_01, cell_g6d3_01), (group_g6d3_02, cell_g6d3_02)]

/-- The tiling `g6d3` passes and covers `[23/252, 463/5000]`. -/
theorem tiling_g6d3_ok :
    Tiling ⟨23, 251⟩ ⟨463, 4999⟩ none (some 3) tiling_g6d3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g6d3
  exact List.forall_mem_cons.2 ⟨⟨group_g6d3_00_ok, cell_g6d3_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g6d3_01_ok, cell_g6d3_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_g6d3_02_ok, cell_g6d3_02_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩

/-- The cells of the tiling `g6d4` of `[463/5000, 4633/50000]`. -/
def tiling_g6d4 : List (Group × Cell) :=
  [(group_g6d4_02, cell_g6d4_02)]

/-- The tiling `g6d4` passes and covers `[463/5000, 4633/50000]`. -/
theorem tiling_g6d4_ok :
    Tiling ⟨463, 4999⟩ ⟨4633, 49999⟩ none (some 4) tiling_g6d4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g6d4
  exact List.forall_mem_cons.2 ⟨⟨group_g6d4_02_ok, cell_g6d4_02_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩

/-- The cells of the tiling `g6dt34` of `[463/5000, 4633/50000]`. -/
def tiling_g6dt34 : List (Group × Cell) :=
  [(group_g6dt34_00, cell_g6dt34_00)]

/-- The tiling `g6dt34` passes and covers `[463/5000, 4633/50000]`. -/
theorem tiling_g6dt34_ok :
    Tiling ⟨463, 4999⟩ ⟨4633, 49999⟩ (some 4) (some 3) tiling_g6dt34 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_g6dt34
  exact List.forall_mem_cons.2 ⟨⟨group_g6dt34_00_ok, cell_g6dt34_00_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩

/-- The cells of the tiling `o1d4` of `[783/10000, 4/49]`. -/
def tiling_o1d4 : List (Group × Cell) :=
  [
    (group_o1d4_00, cell_o1d4_00), (group_o1d4_01, cell_o1d4_01), (group_o1d4_02, cell_o1d4_02),
    (group_o1d4_03, cell_o1d4_03), (group_o1d4_04, cell_o1d4_04), (group_o1d4_05, cell_o1d4_05),
    (group_o1d4_06, cell_o1d4_06), (group_o1d4_07, cell_o1d4_07), (group_o1d4_08, cell_o1d4_08),
    (group_o1d4_09, cell_o1d4_09), (group_o1d4_10, cell_o1d4_10), (group_o1d4_11, cell_o1d4_11),
    (group_o1d4_12, cell_o1d4_12), (group_o1d4_13, cell_o1d4_13), (group_o1d4_14, cell_o1d4_14),
    (group_o1d4_15, cell_o1d4_15), (group_o1d4_16, cell_o1d4_16), (group_o1d4_17, cell_o1d4_17),
    (group_o1d4_18, cell_o1d4_18), (group_o1d4_19, cell_o1d4_19)]

/-- The tiling `o1d4` passes and covers `[783/10000, 4/49]`. -/
theorem tiling_o1d4_ok :
    Tiling ⟨783, 9999⟩ ⟨4, 48⟩ none (some 4) tiling_o1d4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_o1d4
  exact List.forall_mem_cons.2 ⟨⟨group_o1d4_00_ok, cell_o1d4_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_01_ok, cell_o1d4_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_02_ok, cell_o1d4_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_03_ok, cell_o1d4_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_04_ok, cell_o1d4_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_05_ok, cell_o1d4_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_06_ok, cell_o1d4_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_07_ok, cell_o1d4_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_08_ok, cell_o1d4_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_09_ok, cell_o1d4_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_10_ok, cell_o1d4_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_11_ok, cell_o1d4_11_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_12_ok, cell_o1d4_12_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_13_ok, cell_o1d4_13_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_14_ok, cell_o1d4_14_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_15_ok, cell_o1d4_15_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_16_ok, cell_o1d4_16_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_17_ok, cell_o1d4_17_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_18_ok, cell_o1d4_18_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_o1d4_19_ok, cell_o1d4_19_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row6Mid
