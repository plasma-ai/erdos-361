module

public import Erdos361.Certificates.Row5Mid.bandBD2Part00

/-! # A closed signed-phase tiling of Row 5 -/

@[expose] public section

namespace Erdos361.Certificates.Row5Mid

open T7Phase (Group)
open Row6Mid

def tiling_bandBD2 : List (Group × Cell) :=
  [
    (group_bandBD2_00, cell_bandBD2_00), (group_bandBD2_01, cell_bandBD2_01),
    (group_bandBD2_02, cell_bandBD2_02), (group_bandBD2_03, cell_bandBD2_03),
    (group_bandBD2_04, cell_bandBD2_04), (group_bandBD2_05, cell_bandBD2_05),
    (group_bandBD2_06, cell_bandBD2_06), (group_bandBD2_07, cell_bandBD2_07),
    (group_bandBD2_08, cell_bandBD2_08)]

theorem tiling_bandBD2_ok :
    TilingAt phaseCutoff phaseBound ⟨58, 624⟩ ⟨953, 9999⟩ none (some 2) tiling_bandBD2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_bandBD2
  exact List.forall_mem_cons.2 ⟨⟨group_bandBD2_00_ok, cell_bandBD2_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_01_ok, cell_bandBD2_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_02_ok, cell_bandBD2_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_03_ok, cell_bandBD2_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_04_ok, cell_bandBD2_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_05_ok, cell_bandBD2_05_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_06_ok, cell_bandBD2_06_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_07_ok, cell_bandBD2_07_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBD2_08_ok, cell_bandBD2_08_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row5Mid
