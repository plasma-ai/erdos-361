module

public import Erdos361.Certificates.Row26Widths.Settings

/-! # Row 26 width certificates, small minima, orders 47 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- The small-minimum certificate of the core `[0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `1`. -/
def small47_0 : CoreCert :=
  ⟨1, [0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(32, .packing (some (3, 1))),
       (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (2, 2))),
       (39, .packing (some (2, 2))), (40, .packing (some (5, 1))), (41, .packing (some (3, 2))),
       (42, .packing (some (7, 1))), (43, .packing (some (4, 2))), (44, .packing (some (1, 3))),
       (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_0`. -/
theorem small47_0_c0 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_0`. -/
theorem small47_0_c1 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [32] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_0`. -/
theorem small47_0_c2 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [33] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_0`. -/
theorem small47_0_c3 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [32, 33] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_0`. -/
theorem small47_0_c4 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [34] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_0`. -/
theorem small47_0_c5 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [32, 34] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_0`. -/
theorem small47_0_c6 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [33, 34] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_0`. -/
theorem small47_0_c7 : chunkOK (smallSetting 47) small47_0 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [32, 33, 34] = true := by
  decide +kernel

/-- The certificate `small47_0` passes, in 8 chunks. -/
theorem small47_0_ok : coreOK (smallSetting 47) start finish small47_0 = true := by
  refine coreOK_of_chunks [32, 33, 34] [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [32],
    [33], [32, 33], [34], [32, 34], [33, 34], [32, 33, 34]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_0_c0, small47_0_c1, small47_0_c2, small47_0_c3, small47_0_c4, small47_0_c5,
    small47_0_c6, small47_0_c7]

/-- The small-minimum certificate of the core `[0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `4`. -/
def small47_1 : CoreCert :=
  ⟨4, [0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (2, 2))),
       (39, .packing (some (2, 2))), (40, .packing (some (5, 1))), (41, .packing (some (5, 1))),
       (42, .packing (some (3, 2))), (43, .packing (some (4, 2))), (44, .packing (some (1, 3))),
       (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_1`. -/
theorem small47_1_c0 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_1`. -/
theorem small47_1_c1 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_1`. -/
theorem small47_1_c2 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [33] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_1`. -/
theorem small47_1_c3 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 33] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_1`. -/
theorem small47_1_c4 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [34] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_1`. -/
theorem small47_1_c5 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 34] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_1`. -/
theorem small47_1_c6 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [33, 34] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_1`. -/
theorem small47_1_c7 : chunkOK (smallSetting 47) small47_1 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 33, 34] = true := by
  decide +kernel

/-- The certificate `small47_1` passes, in 8 chunks. -/
theorem small47_1_ok : coreOK (smallSetting 47) start finish small47_1 = true := by
  refine coreOK_of_chunks [1, 33, 34] [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1],
    [33], [1, 33], [34], [1, 34], [33, 34], [1, 33, 34]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_1_c0, small47_1_c1, small47_1_c2, small47_1_c3, small47_1_c4, small47_1_c5,
    small47_1_c6, small47_1_c7]

/-- The small-minimum certificate of the core `[0, 1, 2, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `7`. -/
def small47_2 : CoreCert :=
  ⟨7, [0, 1, 2, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))),
       (37, .symmetric 4 (some (3, 1))), (38, .packing (some (3, 1))),
       (39, .symmetric 5 (some (4, 1))), (40, .packing (some (2, 2))),
       (41, .packing (some (5, 1))), (42, .packing (some (3, 2))), (43, .symmetric 10 none),
       (44, .packing (some (1, 3))), (45, .packing (some (1, 3))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_2`. -/
theorem small47_2_c0 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_2`. -/
theorem small47_2_c1 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_2`. -/
theorem small47_2_c2 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_2`. -/
theorem small47_2_c3 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_2`. -/
theorem small47_2_c4 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [34] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_2`. -/
theorem small47_2_c5 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 34] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_2`. -/
theorem small47_2_c6 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2, 34] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_2`. -/
theorem small47_2_c7 : chunkOK (smallSetting 47) small47_2 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2, 34] = true := by
  decide +kernel

/-- The certificate `small47_2` passes, in 8 chunks. -/
theorem small47_2_ok : coreOK (smallSetting 47) start finish small47_2 = true := by
  refine coreOK_of_chunks [1, 2, 34] [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1],
    [2], [1, 2], [34], [1, 34], [2, 34], [1, 2, 34]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_2_c0, small47_2_c1, small47_2_c2, small47_2_c3, small47_2_c4, small47_2_c5,
    small47_2_c6, small47_2_c7]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `10`. -/
def small47_3 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))),
       (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))),
       (40, .packing (some (2, 2))), (41, .packing (some (5, 1))), (42, .packing (some (5, 1))),
       (43, .packing (some (7, 1))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_3`. -/
theorem small47_3_c0 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_3`. -/
theorem small47_3_c1 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_3`. -/
theorem small47_3_c2 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_3`. -/
theorem small47_3_c3 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_3`. -/
theorem small47_3_c4 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_3`. -/
theorem small47_3_c5 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_3`. -/
theorem small47_3_c6 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_3`. -/
theorem small47_3_c7 : chunkOK (smallSetting 47) small47_3 [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `small47_3` passes, in 8 chunks. -/
theorem small47_3_ok : coreOK (smallSetting 47) start finish small47_3 = true := by
  refine coreOK_of_chunks [1, 2, 3] [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_3_c0, small47_3_c1, small47_3_c2, small47_3_c3, small47_3_c4, small47_3_c5,
    small47_3_c6, small47_3_c7]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `13`. -/
def small47_4 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))),
       (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (36, .packing (some (3, 1))),
       (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))),
       (40, .packing (some (2, 2))), (41, .packing (some (2, 2))), (42, .packing (some (5, 1))),
       (43, .packing (some (3, 2))), (44, .packing (some (4, 2))), (45, .packing (some (1, 3))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_4`. -/
theorem small47_4_c0 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_4`. -/
theorem small47_4_c1 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_4`. -/
theorem small47_4_c2 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_4`. -/
theorem small47_4_c3 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_4`. -/
theorem small47_4_c4 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_4`. -/
theorem small47_4_c5 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_4`. -/
theorem small47_4_c6 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_4`. -/
theorem small47_4_c7 : chunkOK (smallSetting 47) small47_4 [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `small47_4` passes, in 8 chunks. -/
theorem small47_4_ok : coreOK (smallSetting 47) start finish small47_4 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_4_c0, small47_4_c1, small47_4_c2, small47_4_c3, small47_4_c4, small47_4_c5,
    small47_4_c6, small47_4_c7]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `16`. -/
def small47_5 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))),
       (40, .packing (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (5, 1))),
       (43, .packing (some (3, 2))), (44, .packing (some (7, 1))), (45, .packing (some (1, 3))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_5`. -/
theorem small47_5_c0 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_5`. -/
theorem small47_5_c1 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_5`. -/
theorem small47_5_c2 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_5`. -/
theorem small47_5_c3 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_5`. -/
theorem small47_5_c4 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_5`. -/
theorem small47_5_c5 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_5`. -/
theorem small47_5_c6 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_5`. -/
theorem small47_5_c7 : chunkOK (smallSetting 47) small47_5 [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `small47_5` passes, in 8 chunks. -/
theorem small47_5_ok : coreOK (smallSetting 47) start finish small47_5 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_5_c0, small47_5_c1, small47_5_c2, small47_5_c3, small47_5_c4, small47_5_c5,
    small47_5_c6, small47_5_c7]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46]` with target `19`. -/
def small47_6 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))),
       (40, .symmetric 4 (some (3, 1))), (41, .packing (some (2, 2))),
       (42, .packing (some (2, 2))), (43, .symmetric 7 none), (44, .packing (some (7, 1))),
       (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_6`. -/
theorem small47_6_c0 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_6`. -/
theorem small47_6_c1 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_6`. -/
theorem small47_6_c2 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_6`. -/
theorem small47_6_c3 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_6`. -/
theorem small47_6_c4 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_6`. -/
theorem small47_6_c5 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_6`. -/
theorem small47_6_c6 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_6`. -/
theorem small47_6_c7 : chunkOK (smallSetting 47) small47_6 [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `small47_6` passes, in 8 chunks. -/
theorem small47_6_ok : coreOK (smallSetting 47) start finish small47_6 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_6_c0, small47_6_c1, small47_6_c2, small47_6_c3, small47_6_c4, small47_6_c5,
    small47_6_c6, small47_6_c7]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46]` with target `22`. -/
def small47_7 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (39, .packing (some (3, 1))),
       (40, .packing (some (3, 1))), (41, .packing (some (3, 1))),
       (42, .symmetric 5 (some (4, 1))), (43, .packing (some (5, 1))),
       (44, .packing (some (3, 2))), (45, .packing (some (1, 3))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small47_7`. -/
theorem small47_7_c0 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small47_7`. -/
theorem small47_7_c1 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `small47_7`. -/
theorem small47_7_c2 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `small47_7`. -/
theorem small47_7_c3 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `small47_7`. -/
theorem small47_7_c4 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `small47_7`. -/
theorem small47_7_c5 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `small47_7`. -/
theorem small47_7_c6 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `small47_7`. -/
theorem small47_7_c7 : chunkOK (smallSetting 47) small47_7 [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `small47_7` passes, in 8 chunks. -/
theorem small47_7_ok : coreOK (smallSetting 47) start finish small47_7 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [small47_7_c0, small47_7_c1, small47_7_c2, small47_7_c3, small47_7_c4, small47_7_c5,
    small47_7_c6, small47_7_c7]

end Erdos361.Certificates.Row26Widths
