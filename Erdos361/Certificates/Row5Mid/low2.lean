module

public import Erdos361.Certificates.Row5Mid.low2Part00

/-! # A closed signed-phase tiling of Row 5 -/

@[expose] public section

namespace Erdos361.Certificates.Row5Mid

open T7Phase (Group)
open Row6Mid

def tiling_low2 : List (Group × Cell) :=
  [
    (group_low2_00, cell_low2_00), (group_low2_01, cell_low2_01), (group_low2_02, cell_low2_02),
    (group_low2_03, cell_low2_03), (group_low2_04, cell_low2_04), (group_low2_05, cell_low2_05),
    (group_low2_06, cell_low2_06), (group_low2_07, cell_low2_07), (group_low2_08, cell_low2_08),
    (group_low2_09, cell_low2_09), (group_low2_10, cell_low2_10), (group_low2_11, cell_low2_11)]

theorem tiling_low2_ok :
    TilingAt phaseCutoff phaseBound ⟨999, 19999⟩ ⟨517, 9999⟩ none none tiling_low2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_low2
  exact List.forall_mem_cons.2 ⟨⟨group_low2_00_ok, cell_low2_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_01_ok, cell_low2_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_02_ok, cell_low2_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_03_ok, cell_low2_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_04_ok, cell_low2_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_05_ok, cell_low2_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_06_ok, cell_low2_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_07_ok, cell_low2_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_08_ok, cell_low2_08_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_09_ok, cell_low2_09_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_10_ok, cell_low2_10_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_low2_11_ok, cell_low2_11_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row5Mid
