module

public import Erdos361.Certificates.Row5Mid.bandAPart00
public import Erdos361.Certificates.Row5Mid.bandAPart01
public import Erdos361.Certificates.Row5Mid.bandAPart02
public import Erdos361.Certificates.Row5Mid.bandAPart03
public import Erdos361.Certificates.Row5Mid.bandAPart04

/-! # A closed signed-phase tiling of Row 5 -/

@[expose] public section

namespace Erdos361.Certificates.Row5Mid

open T7Phase (Group)
open Row6Mid

def tiling_bandA : List (Group × Cell) :=
  [
    (group_bandA_00, cell_bandA_00), (group_bandA_01, cell_bandA_01),
    (group_bandA_02, cell_bandA_02), (group_bandA_03, cell_bandA_03),
    (group_bandA_04, cell_bandA_04), (group_bandA_05, cell_bandA_05),
    (group_bandA_06, cell_bandA_06), (group_bandA_07, cell_bandA_07),
    (group_bandA_08, cell_bandA_08), (group_bandA_09, cell_bandA_09),
    (group_bandA_10, cell_bandA_10), (group_bandA_11, cell_bandA_11),
    (group_bandA_12, cell_bandA_12), (group_bandA_13, cell_bandA_13),
    (group_bandA_14, cell_bandA_14), (group_bandA_15, cell_bandA_15),
    (group_bandA_16, cell_bandA_16), (group_bandA_17, cell_bandA_17),
    (group_bandA_18, cell_bandA_18), (group_bandA_19, cell_bandA_19),
    (group_bandA_20, cell_bandA_20), (group_bandA_21, cell_bandA_21),
    (group_bandA_22, cell_bandA_22), (group_bandA_23, cell_bandA_23),
    (group_bandA_24, cell_bandA_24), (group_bandA_25, cell_bandA_25),
    (group_bandA_26, cell_bandA_26), (group_bandA_27, cell_bandA_27)]

theorem tiling_bandA_ok :
    TilingAt phaseCutoff phaseBound ⟨2, 24⟩ ⟨429, 4999⟩ none none tiling_bandA := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_bandA
  exact List.forall_mem_cons.2 ⟨⟨group_bandA_00_ok, cell_bandA_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_01_ok, cell_bandA_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_02_ok, cell_bandA_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_03_ok, cell_bandA_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_04_ok, cell_bandA_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_05_ok, cell_bandA_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_06_ok, cell_bandA_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_07_ok, cell_bandA_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_08_ok, cell_bandA_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_09_ok, cell_bandA_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_10_ok, cell_bandA_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_11_ok, cell_bandA_11_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_12_ok, cell_bandA_12_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_13_ok, cell_bandA_13_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_14_ok, cell_bandA_14_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_15_ok, cell_bandA_15_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_16_ok, cell_bandA_16_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_17_ok, cell_bandA_17_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_18_ok, cell_bandA_18_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_19_ok, cell_bandA_19_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_20_ok, cell_bandA_20_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_21_ok, cell_bandA_21_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_22_ok, cell_bandA_22_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_23_ok, cell_bandA_23_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_24_ok, cell_bandA_24_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_25_ok, cell_bandA_25_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_26_ok, cell_bandA_26_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandA_27_ok, cell_bandA_27_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row5Mid
