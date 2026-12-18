module

public import Erdos361.Certificates.Row5Mid.bandBT2Part00

/-! # A closed signed-phase tiling of Row 5 -/

@[expose] public section

namespace Erdos361.Certificates.Row5Mid

open T7Phase (Group)
open Row6Mid

def tiling_bandBT2 : List (Group × Cell) :=
  [
    (group_bandBT2_00, cell_bandBT2_00), (group_bandBT2_01, cell_bandBT2_01),
    (group_bandBT2_02, cell_bandBT2_02), (group_bandBT2_03, cell_bandBT2_03),
    (group_bandBT2_04, cell_bandBT2_04), (group_bandBT2_05, cell_bandBT2_05)]

theorem tiling_bandBT2_ok :
    TilingAt phaseCutoff phaseBound ⟨58, 624⟩ ⟨953, 9999⟩ (some 2) none tiling_bandBT2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold tiling_bandBT2
  exact List.forall_mem_cons.2 ⟨⟨group_bandBT2_00_ok, cell_bandBT2_00_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBT2_01_ok, cell_bandBT2_01_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBT2_02_ok, cell_bandBT2_02_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBT2_03_ok, cell_bandBT2_03_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBT2_04_ok, cell_bandBT2_04_ok, rfl, rfl⟩,
    List.forall_mem_cons.2 ⟨⟨group_bandBT2_05_ok, cell_bandBT2_05_ok, rfl, rfl⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

end Erdos361.Certificates.Row5Mid
