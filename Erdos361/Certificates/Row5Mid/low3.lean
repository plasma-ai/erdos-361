module

public import Erdos361.Certificates.Row5Mid.low3Part00
public import Erdos361.Certificates.Row5Mid.low3Part01
public import Erdos361.Certificates.Row5Mid.low3Part02

/-! # A closed signed-phase tiling of Row 5 -/

@[expose] public section

namespace Erdos361.Certificates.Row5Mid

open T7Phase (Group)
open Row6Mid

def tiling_low3 : List (Group × Cell) :=
  [
    (group_low3_00, cell_low3_00), (group_low3_01, cell_low3_01), (group_low3_02, cell_low3_02),
    (group_low3_03, cell_low3_03), (group_low3_04, cell_low3_04), (group_low3_05, cell_low3_05),
    (group_low3_06, cell_low3_06), (group_low3_07, cell_low3_07), (group_low3_08, cell_low3_08),
    (group_low3_09, cell_low3_09), (group_low3_10, cell_low3_10), (group_low3_11, cell_low3_11),
    (group_low3_12, cell_low3_12), (group_low3_13, cell_low3_13), (group_low3_14, cell_low3_14),
    (group_low3_15, cell_low3_15), (group_low3_16, cell_low3_16), (group_low3_17, cell_low3_17),
    (group_low3_18, cell_low3_18), (group_low3_19, cell_low3_19), (group_low3_20, cell_low3_20),
    (group_low3_21, cell_low3_21), (group_low3_22, cell_low3_22), (group_low3_23, cell_low3_23),
    (group_low3_24, cell_low3_24), (group_low3_25, cell_low3_25)]

theorem tiling_low3_ok :
    TilingAt phaseCutoff phaseBound ⟨333, 4999⟩ ⟨143, 1999⟩ none none tiling_low3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_low3
  exact List.forall_mem_cons.2 ⟨⟨group_low3_00_ok, cell_low3_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_01_ok, cell_low3_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_02_ok, cell_low3_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_03_ok, cell_low3_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_04_ok, cell_low3_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_05_ok, cell_low3_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_06_ok, cell_low3_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_07_ok, cell_low3_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_08_ok, cell_low3_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_09_ok, cell_low3_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_10_ok, cell_low3_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_11_ok, cell_low3_11_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_12_ok, cell_low3_12_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_13_ok, cell_low3_13_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_14_ok, cell_low3_14_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_15_ok, cell_low3_15_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_16_ok, cell_low3_16_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_17_ok, cell_low3_17_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_18_ok, cell_low3_18_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_19_ok, cell_low3_19_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_20_ok, cell_low3_20_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_21_ok, cell_low3_21_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_22_ok, cell_low3_22_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_23_ok, cell_low3_23_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_24_ok, cell_low3_24_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low3_25_ok, cell_low3_25_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row5Mid
