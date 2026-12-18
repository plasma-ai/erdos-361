module

public import Erdos361.Certificates.Row24CapOrders.Points

/-!
# Branches of cell C, index 9, cores 0 to 7

The 128 branches of the row 24 pair cap at cell C, index 9 and target 3
whose set `C` is one of the cores 0 to 7, with their dual certificates.
`decide +kernel` checks each core's branches.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

/-- The 16 branches of cell C, index 9 with `C = {0, 1, 4, 5}`. -/
def blockC9_00 : Block := ⟨[0, 1, 4, 5], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[1, 4], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[5], 6, [⟨.pack, [0], 6⟩, ⟨.receiver, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 5], 2, [⟨.pack, [0], 2⟩, ⟨.receiver, [1, 1, 5, 5], 1⟩]⟩,
    ⟨[4, 5], 6, [⟨.pack, [0], 4⟩, ⟨.zero, [4, 4, 4], 2⟩, ⟨.receiver, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 4, 5], 6, [⟨.pack, [0], 4⟩, ⟨.zero, [4, 4, 4], 2⟩, ⟨.receiver, [1, 1, 5, 5], 3⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[4, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[1, 4, 6], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.receiver, [1, 1, 1], 1⟩,
       ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[5, 6], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [6, 6], 1⟩, ⟨.receiver, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 5, 6], 1, [⟨.zero, [1, 5, 6], 1⟩]⟩,
    ⟨[4, 5, 6], 3,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.receiver, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 4, 5, 6], 3, [⟨.zero, [1, 5, 6], 2⟩, ⟨.receiver, [1, 5, 6], 1⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 1, 4, 5}` passes. -/
theorem blockC9_00_ok : blockOK 9 3 pointC0 pointC1 blockC9_00 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 2, 4, 5}`. -/
def blockC9_01 : Block := ⟨[0, 2, 4, 5], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 6, [⟨.pack, [0], 6⟩, ⟨.receiver, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[2, 4], 2, [⟨.pack, [0], 2⟩, ⟨.receiver, [2, 2, 4, 4], 1⟩]⟩,
    ⟨[5], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [5, 5], 1⟩]⟩,
    ⟨[2, 5], 12, [⟨.pack, [0], 6⟩, ⟨.zero, [2, 5, 5], 6⟩, ⟨.receiver, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4, 5], 6, [⟨.pack, [0], 4⟩, ⟨.tail, [5, 5], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[2, 4, 5], 12,
      [⟨.pack, [0], 4⟩, ⟨.zero, [2, 5, 5], 6⟩, ⟨.zero, [4, 4, 4], 2⟩,
       ⟨.receiver, [2, 2, 4, 4], 3⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [6, 6], 1⟩, ⟨.receiver, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[2, 4, 6], 1, [⟨.zero, [2, 4, 6], 1⟩]⟩,
    ⟨[5, 6], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 5, 6], 12,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 5⟩, ⟨.zero, [2, 5, 5], 6⟩, ⟨.receiver, [2, 2, 2, 6], 2⟩]⟩,
    ⟨[4, 5, 6], 6,
      [⟨.pack, [0], 1⟩, ⟨.tail, [5, 5], 3⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[2, 4, 5, 6], 12,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [2, 4, 6], 1⟩, ⟨.receiver, [2, 4, 6], 5⟩, ⟨.zero, [2, 5, 5], 6⟩,
       ⟨.zero, [4, 4, 4], 2⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 2, 4, 5}` passes. -/
theorem blockC9_01_ok : blockOK 9 3 pointC0 pointC1 blockC9_01 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 1, 4, 7}`. -/
def blockC9_02 : Block := ⟨[0, 1, 4, 7], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[1, 4], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[4, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[1, 4, 6], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.receiver, [1, 1, 1], 1⟩,
       ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[4, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 4, 7], 1, [⟨.zero, [1, 4, 7], 1⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[1, 6, 7], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.receiver, [1, 1, 1], 1⟩,
       ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[4, 6, 7], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.receiver, [4, 4, 4], 1⟩,
       ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[1, 4, 6, 7], 2, [⟨.zero, [6, 6], 1⟩, ⟨.zero, [1, 4, 7], 1⟩, ⟨.receiver, [1, 4, 7], 1⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 1, 4, 7}` passes. -/
theorem blockC9_02_ok : blockOK 9 3 pointC0 pointC1 blockC9_02 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 2, 4, 7}`. -/
def blockC9_03 : Block := ⟨[0, 2, 4, 7], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 6, [⟨.pack, [0], 6⟩, ⟨.receiver, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [4, 4, 4], 1⟩]⟩,
    ⟨[2, 4], 2, [⟨.pack, [0], 2⟩, ⟨.receiver, [2, 2, 4, 4], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [6, 6], 1⟩, ⟨.receiver, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 2⟩]⟩,
    ⟨[2, 4, 6], 1, [⟨.zero, [2, 4, 6], 1⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 7], 6, [⟨.pack, [0], 4⟩, ⟨.zero, [7, 7, 7], 2⟩, ⟨.receiver, [2, 2, 2, 2, 2, 2], 1⟩]⟩,
    ⟨[4, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 4, 7], 6, [⟨.pack, [0], 4⟩, ⟨.zero, [7, 7, 7], 2⟩, ⟨.receiver, [2, 2, 4, 4], 3⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[2, 6, 7], 3,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [7, 7, 7], 1⟩, ⟨.receiver, [2, 2, 2, 6], 1⟩]⟩,
    ⟨[4, 6, 7], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [4, 4, 4], 1⟩, ⟨.receiver, [4, 4, 4], 1⟩,
       ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[2, 4, 6, 7], 3, [⟨.zero, [2, 4, 6], 2⟩, ⟨.receiver, [2, 4, 6], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 2, 4, 7}` passes. -/
theorem blockC9_03_ok : blockOK 9 3 pointC0 pointC1 blockC9_03 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 1, 5, 8}`. -/
def blockC9_04 : Block := ⟨[0, 1, 5, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[5], 6, [⟨.pack, [0], 6⟩, ⟨.receiver, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 5], 2, [⟨.pack, [0], 2⟩, ⟨.receiver, [1, 1, 5, 5], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[5, 6], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [6, 6], 1⟩, ⟨.receiver, [5, 5, 5, 6], 1⟩]⟩,
    ⟨[1, 5, 6], 1, [⟨.zero, [1, 5, 6], 1⟩]⟩,
    ⟨[8], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[1, 8], 6, [⟨.pack, [0], 4⟩, ⟨.tail, [8, 8], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[5, 8], 12, [⟨.pack, [0], 6⟩, ⟨.zero, [5, 8, 8], 6⟩, ⟨.receiver, [5, 5, 5, 5, 5, 5], 1⟩]⟩,
    ⟨[1, 5, 8], 12,
      [⟨.pack, [0], 4⟩, ⟨.zero, [1, 1, 1], 2⟩, ⟨.zero, [5, 8, 8], 6⟩,
       ⟨.receiver, [1, 1, 5, 5], 3⟩]⟩,
    ⟨[6, 8], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[1, 6, 8], 6,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.tail, [8, 8], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[5, 6, 8], 12,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 5⟩, ⟨.zero, [5, 8, 8], 6⟩, ⟨.receiver, [5, 5, 5, 6], 2⟩]⟩,
    ⟨[1, 5, 6, 8], 12,
      [⟨.zero, [6, 6], 3⟩, ⟨.receiver, [1, 1, 1], 2⟩, ⟨.zero, [1, 5, 6], 3⟩,
       ⟨.receiver, [1, 5, 6], 3⟩, ⟨.zero, [5, 8, 8], 6⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 1, 5, 8}` passes. -/
theorem blockC9_04_ok : blockOK 9 3 pointC0 pointC1 blockC9_04 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 2, 5, 8}`. -/
def blockC9_05 : Block := ⟨[0, 2, 5, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [2, 2], 1⟩]⟩,
    ⟨[5], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [5, 5], 1⟩]⟩,
    ⟨[2, 5], 4, [⟨.pack, [0], 2⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [2, 5, 5], 2⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[5, 6], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 5, 6], 4, [⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [2, 5, 5], 2⟩]⟩,
    ⟨[8], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[2, 8], 4, [⟨.pack, [0], 2⟩, ⟨.tail, [8, 8], 1⟩, ⟨.zero, [2, 2, 8], 2⟩]⟩,
    ⟨[5, 8], 4, [⟨.pack, [0], 2⟩, ⟨.tail, [5, 5], 1⟩, ⟨.zero, [5, 8, 8], 2⟩]⟩,
    ⟨[2, 5, 8], 3, [⟨.zero, [2, 2, 8], 1⟩, ⟨.zero, [2, 5, 5], 1⟩, ⟨.zero, [5, 8, 8], 1⟩]⟩,
    ⟨[6, 8], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.tail, [8, 8], 1⟩]⟩,
    ⟨[2, 6, 8], 4, [⟨.zero, [6, 6], 2⟩, ⟨.tail, [8, 8], 1⟩, ⟨.zero, [2, 2, 8], 2⟩]⟩,
    ⟨[5, 6, 8], 4, [⟨.tail, [5, 5], 1⟩, ⟨.zero, [6, 6], 2⟩, ⟨.zero, [5, 8, 8], 2⟩]⟩,
    ⟨[2, 5, 6, 8], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.receiver, [2, 2, 8], 2⟩, ⟨.zero, [2, 5, 5], 1⟩,
       ⟨.receiver, [2, 5, 5], 1⟩, ⟨.zero, [5, 8, 8], 2⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 2, 5, 8}` passes. -/
theorem blockC9_05_ok : blockOK 9 3 pointC0 pointC1 blockC9_05 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 1, 7, 8}`. -/
def blockC9_06 : Block := ⟨[0, 1, 7, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[1], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [1, 1, 1], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[1, 6], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 2⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[1, 7], 3, [⟨.pack, [0], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[1, 6, 7], 6,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.receiver, [1, 1, 1], 1⟩,
       ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[8], 6, [⟨.pack, [0], 6⟩, ⟨.receiver, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[1, 8], 6, [⟨.pack, [0], 4⟩, ⟨.zero, [1, 1, 1], 2⟩, ⟨.receiver, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[6, 8], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [6, 6], 1⟩, ⟨.receiver, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[1, 6, 8], 3,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩, ⟨.zero, [1, 1, 1], 1⟩, ⟨.receiver, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[7, 8], 2, [⟨.pack, [0], 2⟩, ⟨.receiver, [7, 7, 8, 8], 1⟩]⟩,
    ⟨[1, 7, 8], 6, [⟨.pack, [0], 4⟩, ⟨.zero, [1, 1, 1], 2⟩, ⟨.receiver, [7, 7, 8, 8], 3⟩]⟩,
    ⟨[6, 7, 8], 1, [⟨.zero, [6, 7, 8], 1⟩]⟩,
    ⟨[1, 6, 7, 8], 3, [⟨.receiver, [1, 1, 1], 1⟩, ⟨.zero, [6, 7, 8], 3⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 1, 7, 8}` passes. -/
theorem blockC9_06_ok : blockOK 9 3 pointC0 pointC1 blockC9_06 = true := by decide +kernel

/-- The 16 branches of cell C, index 9 with `C = {0, 2, 7, 8}`. -/
def blockC9_07 : Block := ⟨[0, 2, 7, 8], [
    ⟨[], 1, [⟨.pack, [0], 1⟩]⟩,
    ⟨[2], 2, [⟨.pack, [0], 2⟩, ⟨.tail, [2, 2], 1⟩]⟩,
    ⟨[6], 2, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[2, 6], 2, [⟨.pack, [0], 1⟩, ⟨.tail, [2, 2], 1⟩, ⟨.zero, [6, 6], 1⟩]⟩,
    ⟨[7], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [7, 7, 7], 1⟩]⟩,
    ⟨[2, 7], 6, [⟨.pack, [0], 4⟩, ⟨.tail, [2, 2], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[6, 7], 6, [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[2, 6, 7], 6,
      [⟨.pack, [0], 1⟩, ⟨.tail, [2, 2], 3⟩, ⟨.zero, [6, 6], 3⟩, ⟨.zero, [7, 7, 7], 2⟩]⟩,
    ⟨[8], 6, [⟨.pack, [0], 6⟩, ⟨.receiver, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[2, 8], 12, [⟨.pack, [0], 6⟩, ⟨.zero, [2, 2, 8], 6⟩, ⟨.receiver, [8, 8, 8, 8, 8, 8], 1⟩]⟩,
    ⟨[6, 8], 3, [⟨.pack, [0], 2⟩, ⟨.zero, [6, 6], 1⟩, ⟨.receiver, [6, 8, 8, 8], 1⟩]⟩,
    ⟨[2, 6, 8], 12,
      [⟨.pack, [0], 1⟩, ⟨.zero, [6, 6], 5⟩, ⟨.zero, [2, 2, 8], 6⟩, ⟨.receiver, [6, 8, 8, 8], 2⟩]⟩,
    ⟨[7, 8], 2, [⟨.pack, [0], 2⟩, ⟨.receiver, [7, 7, 8, 8], 1⟩]⟩,
    ⟨[2, 7, 8], 12,
      [⟨.pack, [0], 4⟩, ⟨.zero, [2, 2, 8], 6⟩, ⟨.zero, [7, 7, 7], 2⟩,
       ⟨.receiver, [7, 7, 8, 8], 3⟩]⟩,
    ⟨[6, 7, 8], 1, [⟨.zero, [6, 7, 8], 1⟩]⟩,
    ⟨[2, 6, 7, 8], 12,
      [⟨.zero, [6, 6], 3⟩, ⟨.zero, [2, 2, 8], 1⟩, ⟨.receiver, [2, 2, 8], 5⟩, ⟨.zero, [6, 7, 8], 6⟩,
       ⟨.zero, [7, 7, 7], 2⟩]⟩]⟩

/-- Every branch of cell C, index 9 with `C = {0, 2, 7, 8}` passes. -/
theorem blockC9_07_ok : blockOK 9 3 pointC0 pointC1 blockC9_07 = true := by decide +kernel

end Erdos361.Certificates.Row24CapOrders
