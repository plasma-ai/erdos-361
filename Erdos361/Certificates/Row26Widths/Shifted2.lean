module

public import Erdos361.Certificates.Row26Widths.Settings

/-! # Row 26 width certificates, shifted minima, orders 47 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46]` with target `25`. -/
def shifted47_8 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))),
       (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))),
       (43, .packing (some (2, 2))), (44, .packing (some (5, 1))), (45, .packing (some (4, 2))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c0 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c1 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c2 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c3 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c4 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c5 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c6 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_8`. -/
theorem shifted47_8_c7 : chunkOK (shiftedSetting 47) shifted47_8 [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_8` passes, in 8 chunks. -/
theorem shifted47_8_ok : coreOK (shiftedSetting 47) start finish shifted47_8 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_8_c0, shifted47_8_c1, shifted47_8_c2, shifted47_8_c3, shifted47_8_c4,
    shifted47_8_c5, shifted47_8_c6, shifted47_8_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46]` with target `28`. -/
def shifted47_9 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))),
       (43, .packing (some (2, 2))), (44, .packing (some (5, 1))), (45, .packing (some (7, 1))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c0 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c1 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c2 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c3 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c4 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c5 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c6 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_9`. -/
theorem shifted47_9_c7 : chunkOK (shiftedSetting 47) shifted47_9 [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_9` passes, in 8 chunks. -/
theorem shifted47_9_ok : coreOK (shiftedSetting 47) start finish shifted47_9 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_9_c0, shifted47_9_c1, shifted47_9_c2, shifted47_9_c3, shifted47_9_c4,
    shifted47_9_c5, shifted47_9_c6, shifted47_9_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46]` with target `31`. -/
def shifted47_10 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (7, 1))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))),
       (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (42, .packing (some (3, 1))),
       (43, .symmetric 4 (some (3, 1))), (44, .packing (some (2, 2))),
       (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c0 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c1 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c2 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c3 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c4 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c5 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c6 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_10`. -/
theorem shifted47_10_c7 : chunkOK (shiftedSetting 47) shifted47_10 [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_10` passes, in 8 chunks. -/
theorem shifted47_10_ok : coreOK (shiftedSetting 47) start finish shifted47_10 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_10_c0, shifted47_10_c1, shifted47_10_c2, shifted47_10_c3, shifted47_10_c4,
    shifted47_10_c5, shifted47_10_c6, shifted47_10_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46]` with target `34`. -/
def shifted47_11 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (4, 2))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))),
       (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (43, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (5, 1))),
       (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c0 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c1 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c2 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c3 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c4 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c5 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c6 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_11`. -/
theorem shifted47_11_c7 : chunkOK (shiftedSetting 47) shifted47_11 [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_11` passes, in 8 chunks. -/
theorem shifted47_11_ok : coreOK (shiftedSetting 47) start finish shifted47_11 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_11_c0, shifted47_11_c1, shifted47_11_c2, shifted47_11_c3, shifted47_11_c4,
    shifted47_11_c5, shifted47_11_c6, shifted47_11_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46]` with target `37`. -/
def shifted47_12 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (1, 3))), (4, .packing (some (7, 1))), (5, .packing (some (5, 1))),
       (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))),
       (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (44, .packing (some (3, 1))),
       (45, .symmetric 5 (some (4, 1))), (46, .symmetric 10 none)], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c0 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c1 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c2 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c3 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c4 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c5 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c6 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_12`. -/
theorem shifted47_12_c7 : chunkOK (shiftedSetting 47) shifted47_12 [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_12` passes, in 8 chunks. -/
theorem shifted47_12_ok : coreOK (shiftedSetting 47) start finish shifted47_12 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_12_c0, shifted47_12_c1, shifted47_12_c2, shifted47_12_c3, shifted47_12_c4,
    shifted47_12_c5, shifted47_12_c6, shifted47_12_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46]` with target `40`. -/
def shifted47_13 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (1, 3))), (4, .symmetric 10 none), (5, .packing (some (3, 2))),
       (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1))),
       (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (45, .packing (some (3, 1))),
       (46, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c0 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c1 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c2 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c3 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c4 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c5 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c6 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_13`. -/
theorem shifted47_13_c7 : chunkOK (shiftedSetting 47) shifted47_13 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_13` passes, in 8 chunks. -/
theorem shifted47_13_ok : coreOK (shiftedSetting 47) start finish shifted47_13 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_13_c0, shifted47_13_c1, shifted47_13_c2, shifted47_13_c3, shifted47_13_c4,
    shifted47_13_c5, shifted47_13_c6, shifted47_13_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46]` with target `43`. -/
def shifted47_14 : CoreCert :=
  ⟨43, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (1, 3))), (4, .packing (some (4, 2))), (5, .packing (some (3, 2))),
       (6, .packing (some (5, 1))), (7, .packing (some (5, 1))), (8, .packing (some (2, 2))),
       (9, .packing (some (2, 2))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))),
       (46, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c0 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c1 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c2 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c3 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c4 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c5 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c6 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_14`. -/
theorem shifted47_14_c7 : chunkOK (shiftedSetting 47) shifted47_14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_14` passes, in 8 chunks. -/
theorem shifted47_14_ok : coreOK (shiftedSetting 47) start finish shifted47_14 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_14_c0, shifted47_14_c1, shifted47_14_c2, shifted47_14_c3, shifted47_14_c4,
    shifted47_14_c5, shifted47_14_c6, shifted47_14_c7]

/-- The shifted-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]` with target `46`. -/
def shifted47_15 : CoreCert :=
  ⟨46, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (1, 3))), (4, .packing (some (4, 2))), (5, .packing (some (7, 1))),
       (6, .packing (some (3, 2))), (7, .packing (some (5, 1))), (8, .packing (some (2, 2))),
       (9, .packing (some (2, 2))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))),
       (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c0 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c1 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1] = true := by
  decide +kernel

/-- Chunk 2 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c2 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [2] = true := by
  decide +kernel

/-- Chunk 3 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c3 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2] = true := by
  decide +kernel

/-- Chunk 4 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c4 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [3] = true := by
  decide +kernel

/-- Chunk 5 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c5 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 3] = true := by
  decide +kernel

/-- Chunk 6 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c6 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [2, 3] = true := by
  decide +kernel

/-- Chunk 7 of the coverage of `shifted47_15`. -/
theorem shifted47_15_c7 : chunkOK (shiftedSetting 47) shifted47_15 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [1, 2, 3] = true := by
  decide +kernel

/-- The certificate `shifted47_15` passes, in 8 chunks. -/
theorem shifted47_15_ok : coreOK (shiftedSetting 47) start finish shifted47_15 = true := by
  refine coreOK_of_chunks [1, 2, 3] [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] [[], [1], [2],
    [1, 2], [3], [1, 3], [2, 3], [1, 2, 3]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [shifted47_15_c0, shifted47_15_c1, shifted47_15_c2, shifted47_15_c3, shifted47_15_c4,
    shifted47_15_c5, shifted47_15_c6, shifted47_15_c7]

end Erdos361.Certificates.Row26Widths
