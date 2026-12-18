module

public import Erdos361.Certificates.T3Pairs.Checker

/-!
# Blocks of the T3 pairs certificate

The 160 branches at the indices 7 and 9, with targets 6 and 3, grouped by their set `C`
with their dual certificates. `decide +kernel` checks each core's branches.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Pairs

/-- The 8 branches of index 7 with `C = {0, 1, 2}`. -/
def block7_0 : Block := ⟨[0, 1, 2], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [1, 1, 1, 1, 1, 1], 1⟩]⟩,
    ⟨[2], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [2, 2, 2], 1⟩]⟩,
    ⟨[1, 2], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [2, 2, 2], 1⟩, ⟨.zero, [1, 1, 1, 1, 2], 1⟩]⟩,
    ⟨[3], 1, [⟨.zero, [3, 3], 1⟩]⟩,
    ⟨[1, 3], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 1⟩, ⟨.zero, [1, 1, 1, 3], 1⟩]⟩,
    ⟨[2, 3], 3, [⟨.zero, [3, 3], 2⟩, ⟨.zero, [2, 2, 2], 1⟩]⟩,
    ⟨[1, 2, 3], 1, [⟨.zero, [1, 2, 3], 1⟩]⟩]⟩

/-- Every branch of index 7 with `C = {0, 1, 2}` passes. -/
theorem block7_0_ok : blockOK 7 6 block7_0 = true := by decide +kernel

/-- The 8 branches of index 7 with `C = {0, 1, 4}`. -/
def block7_1 : Block := ⟨[0, 1, 4], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [1, 1], 1⟩]⟩,
    ⟨[3], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 1⟩]⟩,
    ⟨[1, 3], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [1, 1], 1⟩, ⟨.zero, [3, 3], 1⟩]⟩,
    ⟨[4], 5, [⟨.pack, [0], 4⟩, ⟨.zero, [4, 4, 4, 4, 4], 1⟩]⟩,
    ⟨[1, 4], 10, [⟨.pack, [0], 4⟩, ⟨.zero, [1, 1, 4], 5⟩, ⟨.zero, [4, 4, 4, 4, 4], 1⟩]⟩,
    ⟨[3, 4], 10, [⟨.pack, [0], 3⟩, ⟨.zero, [3, 3], 5⟩, ⟨.zero, [4, 4, 4, 4, 4], 2⟩]⟩,
    ⟨[1, 3, 4], 12,
      [⟨.tail, [1, 4], 2⟩, ⟨.zero, [3, 3], 6⟩, ⟨.zero, [1, 1, 4], 5⟩,
       ⟨.zero, [4, 4, 4, 4, 4], 1⟩]⟩]⟩

/-- Every branch of index 7 with `C = {0, 1, 4}` passes. -/
theorem block7_1_ok : blockOK 7 6 block7_1 = true := by decide +kernel

/-- The 8 branches of index 7 with `C = {0, 2, 5}`. -/
def block7_2 : Block := ⟨[0, 2, 5], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [2, 2, 2], 1⟩]⟩,
    ⟨[3], 1, [⟨.zero, [3, 3], 1⟩]⟩,
    ⟨[2, 3], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 3⟩, ⟨.zero, [2, 2, 2], 2⟩]⟩,
    ⟨[5], 4, [⟨.pack, [0], 3⟩, ⟨.zero, [5, 5, 5, 5], 1⟩]⟩,
    ⟨[2, 5], 12, [⟨.pack, [0], 5⟩, ⟨.zero, [2, 2, 2], 4⟩, ⟨.zero, [5, 5, 5, 5], 3⟩]⟩,
    ⟨[3, 5], 4, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 1⟩, ⟨.zero, [3, 5, 5], 2⟩]⟩,
    ⟨[2, 3, 5], 8,
      [⟨.tail, [2, 2], 1⟩, ⟨.zero, [3, 3], 2⟩, ⟨.zero, [2, 2, 2], 2⟩, ⟨.zero, [3, 5, 5], 4⟩]⟩]⟩

/-- Every branch of index 7 with `C = {0, 2, 5}` passes. -/
theorem block7_2_ok : blockOK 7 6 block7_2 = true := by decide +kernel

/-- The 8 branches of index 7 with `C = {0, 4, 5}`. -/
def block7_3 : Block := ⟨[0, 4, 5], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[3], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 1⟩]⟩,
    ⟨[4], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [4, 4], 1⟩]⟩,
    ⟨[3, 4], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 1⟩, ⟨.tail, [4, 4], 1⟩]⟩,
    ⟨[5], 4, [⟨.pack, [0], 3⟩, ⟨.zero, [5, 5, 5, 5], 1⟩]⟩,
    ⟨[3, 5], 4, [⟨.pack, [0], 1⟩, ⟨.zero, [3, 3], 1⟩, ⟨.zero, [3, 5, 5], 2⟩]⟩,
    ⟨[4, 5], 8, [⟨.pack, [0], 3⟩, ⟨.zero, [4, 4, 5], 4⟩, ⟨.zero, [5, 5, 5, 5], 1⟩]⟩,
    ⟨[3, 4, 5], 5,
      [⟨.zero, [3, 3], 2⟩, ⟨.tail, [4, 5], 1⟩, ⟨.zero, [3, 5, 5], 1⟩, ⟨.zero, [4, 4, 5], 2⟩]⟩]⟩

/-- Every branch of index 7 with `C = {0, 4, 5}` passes. -/
theorem block7_3_ok : blockOK 7 6 block7_3 = true := by decide +kernel

/-- The cores of index 7 with their branches, in the order of `Kernel.cores`. -/
def blocks7 : List Block := [block7_0, block7_1, block7_2, block7_3]

/-- Every branch of index 7 passes. -/
theorem blocks7_ok : blocks7.all (blockOK 7 6) = true := by
  simp only [blocks7, List.all_cons, List.all_nil, block7_0_ok, block7_1_ok, block7_2_ok,
    block7_3_ok, Bool.and_true]

/-- The cores of index 7 are those of `Kernel.cores`. -/
theorem blocks7_cores : blocks7.map Block.core = Kernel.cores 7 6 := by
  decide +kernel

/-- The 16 branches of index 9 with `C = {0, 1, 4, 5}`. -/
def block9_0 : Block := ⟨[0, 1, 4, 5], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[1, 4], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[5], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 5], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [1, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[4, 5], 6, [⟨.pack, [0], 3⟩, ⟨.zero, [4, 4, 4], 2⟩, ⟨.zero, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 4, 5], 12,
      [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 3⟩, ⟨.zero, [4, 4, 4], 4⟩, ⟨.zero, [1, 5, 5, 5, 5], 3⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[4, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[1, 4, 6], 12,
      [⟨.tail, [4, 4], 3⟩, ⟨.zero, [6, 6], 6⟩, ⟨.zero, [1, 1, 1], 4⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[5, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 5, 6], 1, [⟨.zero, [1, 5, 6], 1⟩]⟩,
    ⟨[4, 5, 6], 3, [⟨.zero, [6, 6], 1⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 4, 5, 6], 6,
      [⟨.tail, [5, 6], 3⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [1, 5, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 1, 4, 5}` passes. -/
theorem block9_0_ok : blockOK 9 3 block9_0 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 2, 4, 5}`. -/
def block9_1 : Block := ⟨[0, 2, 4, 5], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[2, 4], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [2, 2, 2, 2, 4], 1⟩]⟩,
    ⟨[5], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [5, 5], 1⟩]⟩,
    ⟨[2, 5], 12, [⟨.pack, [0], 5⟩, ⟨.zero, [2, 5, 5], 6⟩, ⟨.zero, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4, 5], 6, [⟨.pack, [0], 4⟩, ⟨.tail, [5, 5], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[2, 4, 5], 12,
      [⟨.pack, [0], 1⟩, ⟨.zero, [2, 5, 5], 6⟩, ⟨.zero, [4, 4, 4], 4⟩,
       ⟨.zero, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[2, 4, 6], 1, [⟨.zero, [2, 4, 6], 1⟩]⟩,
    ⟨[5, 6], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 5, 6], 7,
      [⟨.tail, [2, 5], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [2, 5, 5], 3⟩, ⟨.zero, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 5, 6], 6, [⟨.tail, [5, 5], 3⟩, ⟨.zero, [6, 6], 4⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[2, 4, 5, 6], 7,
      [⟨.tail, [2, 5], 5⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [2, 4, 6], 1⟩, ⟨.zero, [2, 5, 5], 1⟩,
       ⟨.zero, [4, 4, 4], 2⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 2, 4, 5}` passes. -/
theorem block9_1_ok : blockOK 9 3 block9_1 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 1, 4, 7}`. -/
def block9_2 : Block := ⟨[0, 1, 4, 7], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[1, 4], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[4, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[1, 4, 6], 4,
      [⟨.tail, [1, 4], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[4, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 4, 7], 1, [⟨.zero, [1, 4, 7], 1⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[1, 6, 7], 4,
      [⟨.tail, [1, 7], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[4, 6, 7], 4,
      [⟨.tail, [4, 7], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 4, 6, 7], 4,
      [⟨.tail, [1, 7], 2⟩, ⟨.tail, [4, 4], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 4, 7], 2⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 1, 4, 7}` passes. -/
theorem block9_2_ok : blockOK 9 3 block9_2 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 2, 4, 7}`. -/
def block9_3 : Block := ⟨[0, 2, 4, 7], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[2, 4], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [2, 2, 2, 2, 4], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[2, 4, 6], 1, [⟨.zero, [2, 4, 6], 1⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 7], 6, [⟨.pack, [0], 3⟩, ⟨.zero, [7, 7, 7], 2⟩, ⟨.zero, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 4, 7], 6,
      [⟨.pack, [0], 1⟩, ⟨.zero, [4, 4, 4], 2⟩, ⟨.zero, [7, 7, 7], 2⟩,
       ⟨.zero, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[2, 6, 7], 3, [⟨.zero, [6, 6], 1⟩, ⟨.zero, [7, 7, 7], 1⟩, ⟨.zero, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 6, 7], 12,
      [⟨.zero, [6, 6], 6⟩, ⟨.tail, [7, 7], 3⟩, ⟨.zero, [4, 4, 4], 4⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[2, 4, 6, 7], 6,
      [⟨.tail, [2, 6], 2⟩, ⟨.tail, [4, 4], 1⟩, ⟨.zero, [2, 4, 6], 4⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 2, 4, 7}` passes. -/
theorem block9_3_ok : blockOK 9 3 block9_3 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 1, 5, 8}`. -/
def block9_4 : Block := ⟨[0, 1, 5, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[5], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 5], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [1, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[5, 6], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 5, 6], 1, [⟨.zero, [1, 5, 6], 1⟩]⟩,
    ⟨[8], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[1, 8], 6, [⟨.pack, [0], 4⟩, ⟨.tail, [8, 8], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[5, 8], 12, [⟨.pack, [0], 5⟩, ⟨.zero, [5, 8, 8], 6⟩, ⟨.zero, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 5, 8], 12,
      [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 4⟩, ⟨.zero, [5, 8, 8], 6⟩,
       ⟨.zero, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[6, 8], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[1, 6, 8], 6,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.tail, [8, 8], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[5, 6, 8], 7,
      [⟨.tail, [5, 8], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [5, 8, 8], 3⟩, ⟨.zero, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 5, 6, 8], 7,
      [⟨.tail, [5, 8], 5⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 2⟩, ⟨.zero, [1, 5, 6], 1⟩,
       ⟨.zero, [5, 8, 8], 1⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 1, 5, 8}` passes. -/
theorem block9_4_ok : blockOK 9 3 block9_4 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 2, 5, 8}`. -/
def block9_5 : Block := ⟨[0, 2, 5, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [2, 2], 1⟩]⟩,
    ⟨[5], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [5, 5], 1⟩]⟩,
    ⟨[2, 5], 4, [⟨.pack, [0], 2⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [2, 5, 5], 2⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 2, [⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 2⟩]⟩,
    ⟨[5, 6], 2, [⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 2⟩]⟩,
    ⟨[2, 5, 6], 4, [⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [2, 5, 5], 2⟩]⟩,
    ⟨[8], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[2, 8], 4, [⟨.pack, [0], 2⟩, ⟨.tail, [8, 8], 1⟩, ⟨.zero, [2, 2, 8], 2⟩]⟩,
    ⟨[5, 8], 4, [⟨.pack, [0], 2⟩, ⟨.tail, [5, 5], 1⟩, ⟨.zero, [5, 8, 8], 2⟩]⟩,
    ⟨[2, 5, 8], 3, [⟨.zero, [2, 2, 8], 1⟩, ⟨.zero, [2, 5, 5], 1⟩, ⟨.zero, [5, 8, 8], 1⟩]⟩,
    ⟨[6, 8], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[2, 6, 8], 4, [⟨.zero, [6, 6], 2⟩, ⟨.tail, [8, 8], 1⟩, ⟨.zero, [2, 2, 8], 2⟩]⟩,
    ⟨[5, 6, 8], 4, [⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [5, 8, 8], 2⟩]⟩,
    ⟨[2, 5, 6, 8], 12,
      [⟨.tail, [2, 8], 8⟩, ⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 6⟩, ⟨.zero, [2, 5, 5], 4⟩,
       ⟨.zero, [5, 8, 8], 2⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 2, 5, 8}` passes. -/
theorem block9_5_ok : blockOK 9 3 block9_5 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 1, 7, 8}`. -/
def block9_6 : Block := ⟨[0, 1, 7, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[1, 6, 7], 12,
      [⟨.zero, [6, 6], 6⟩, ⟨.tail, [7, 7], 3⟩, ⟨.zero, [1, 1, 1], 4⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[8], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[1, 8], 6, [⟨.pack, [0], 3⟩, ⟨.zero, [1, 1, 1], 2⟩, ⟨.zero, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[6, 8], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[1, 6, 8], 3, [⟨.zero, [6, 6], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[7, 8], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩, ⟨.zero, [7, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[1, 7, 8], 12,
      [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 4⟩, ⟨.zero, [7, 7, 7], 3⟩, ⟨.zero, [7, 8, 8, 8, 8], 3⟩]⟩,
    ⟨[6, 7, 8], 1, [⟨.zero, [6, 7, 8], 1⟩]⟩,
    ⟨[1, 6, 7, 8], 6,
      [⟨.tail, [6, 8], 3⟩, ⟨.zero, [1, 1, 1], 2⟩, ⟨.zero, [6, 7, 8], 3⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 1, 7, 8}` passes. -/
theorem block9_6_ok : blockOK 9 3 block9_6 = true := by decide +kernel

/-- The 16 branches of index 9 with `C = {0, 2, 7, 8}`. -/
def block9_7 : Block := ⟨[0, 2, 7, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [2, 2], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 7], 6, [⟨.pack, [0], 4⟩, ⟨.tail, [2, 2], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[6, 7], 3, [⟨.zero, [6, 6], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 6, 7], 6, [⟨.tail, [2, 2], 3⟩, ⟨.zero, [6, 6], 4⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[8], 6, [⟨.pack, [0], 5⟩, ⟨.zero, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[2, 8], 12, [⟨.pack, [0], 5⟩, ⟨.zero, [2, 2, 8], 6⟩, ⟨.zero, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[6, 8], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[2, 6, 8], 7,
      [⟨.tail, [2, 8], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [2, 2, 8], 3⟩, ⟨.zero, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[7, 8], 4, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩, ⟨.zero, [7, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[2, 7, 8], 12,
      [⟨.pack, [0], 1⟩, ⟨.zero, [2, 2, 8], 6⟩, ⟨.zero, [7, 7, 7], 2⟩, ⟨.zero, [7, 7, 8, 8], 3⟩]⟩,
    ⟨[6, 7, 8], 1, [⟨.zero, [6, 7, 8], 1⟩]⟩,
    ⟨[2, 6, 7, 8], 7,
      [⟨.tail, [2, 8], 5⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [2, 2, 8], 1⟩, ⟨.zero, [6, 7, 8], 1⟩,
       ⟨.zero, [7, 7, 7], 2⟩]⟩]⟩

/-- Every branch of index 9 with `C = {0, 2, 7, 8}` passes. -/
theorem block9_7_ok : blockOK 9 3 block9_7 = true := by decide +kernel

/-- The cores of index 9 with their branches, in the order of `Kernel.cores`. -/
def blocks9 : List Block := [block9_0, block9_1, block9_2, block9_3, block9_4, block9_5, block9_6,
    block9_7]

/-- Every branch of index 9 passes. -/
theorem blocks9_ok : blocks9.all (blockOK 9 3) = true := by
  simp only [blocks9, List.all_cons, List.all_nil, block9_0_ok, block9_1_ok, block9_2_ok,
    block9_3_ok, block9_4_ok, block9_5_ok, block9_6_ok, block9_7_ok, Bool.and_true]

/-- The cores of index 9 are those of `Kernel.cores`. -/
theorem blocks9_cores : blocks9.map Block.core = Kernel.cores 9 3 := by
  decide +kernel
end Erdos361.Certificates.T3Pairs
