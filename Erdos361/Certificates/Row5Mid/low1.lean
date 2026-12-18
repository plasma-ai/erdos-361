module

public import Erdos361.Certificates.Row5Mid.low1Part00
public import Erdos361.Certificates.Row5Mid.low1Part01

/-! # A closed signed-phase tiling of Row 5 -/

@[expose] public section

namespace Erdos361.Certificates.Row5Mid

open T7Phase (Group)
open Row6Mid

def tiling_low1 : List (Group × Cell) :=
  [
    (group_low1_00, cell_low1_00), (group_low1_01, cell_low1_01), (group_low1_02, cell_low1_02),
    (group_low1_03, cell_low1_03), (group_low1_04, cell_low1_04), (group_low1_05, cell_low1_05),
    (group_low1_06, cell_low1_06), (group_low1_07, cell_low1_07), (group_low1_08, cell_low1_08),
    (group_low1_09, cell_low1_09), (group_low1_10, cell_low1_10), (group_low1_11, cell_low1_11),
    (group_low1_12, cell_low1_12), (group_low1_13, cell_low1_13)]

theorem tiling_low1_ok :
    TilingAt phaseCutoff phaseBound ⟨223, 4999⟩ ⟨23, 499⟩ none none tiling_low1 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_low1
  exact List.forall_mem_cons.2 ⟨⟨group_low1_00_ok, cell_low1_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_01_ok, cell_low1_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_02_ok, cell_low1_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_03_ok, cell_low1_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_04_ok, cell_low1_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_05_ok, cell_low1_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_06_ok, cell_low1_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_07_ok, cell_low1_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_08_ok, cell_low1_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_09_ok, cell_low1_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_10_ok, cell_low1_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_11_ok, cell_low1_11_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_12_ok, cell_low1_12_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low1_13_ok, cell_low1_13_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row5Mid
