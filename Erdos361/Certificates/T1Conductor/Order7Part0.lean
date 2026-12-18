module

public import Erdos361.Certificates.T1Conductor.Gates

/-! # Order 7 conductor supports, part 0 -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- Conductor certificates at order 7 and support size 0. -/
def order7Level0 : List Entry := [
  ⟨[], [
    ⟨1, []⟩
  ]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The order-7 level 0 covers all supports and gates. -/
theorem order7Level0_ok : levelOK 7 1 0 gates7 order7Level0 = true := by
  decide +kernel

/-- Conductor certificates at order 7 and support size 1. -/
def order7Level1 : List Entry := [
  ⟨[2], [
    ⟨1, []⟩,
    ⟨4, [⟨true, [2, 2, 2, 2], 1⟩]⟩
  ]⟩,
  ⟨[3], [
    ⟨1, []⟩,
    ⟨5, [⟨true, [3, 3, 3, 3, 3], 1⟩]⟩
  ]⟩,
  ⟨[4], [
    ⟨1, []⟩,
    ⟨2, [⟨true, [4, 4], 1⟩]⟩
  ]⟩,
  ⟨[5], [
    ⟨1, []⟩,
    ⟨3, [⟨true, [5, 5, 5], 1⟩]⟩
  ]⟩,
  ⟨[6], [
    ⟨1, []⟩,
    ⟨6, [⟨true, [6, 6, 6, 6, 6, 6], 1⟩]⟩
  ]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The order-7 level 1 covers all supports and gates. -/
theorem order7Level1_ok : levelOK 7 1 1 gates7 order7Level1 = true := by
  decide +kernel

/-- Conductor certificates at order 7 and support size 2. -/
def order7Level2 : List Entry := [
  ⟨[2, 3], [
    ⟨1, []⟩,
    ⟨8, [⟨true, [2, 3, 3], 4⟩, ⟨true, [2, 2, 2, 2], 1⟩]⟩
  ]⟩,
  ⟨[2, 4], [
    ⟨1, []⟩,
    ⟨4, [⟨true, [4, 4], 1⟩, ⟨true, [2, 2, 4], 2⟩]⟩
  ]⟩,
  ⟨[2, 5], [
    ⟨1, []⟩,
    ⟨12, [⟨true, [5, 5, 5], 4⟩, ⟨true, [2, 2, 2, 2], 3⟩]⟩
  ]⟩,
  ⟨[2, 6], [
    ⟨1, []⟩,
    ⟨1, [⟨true, [2, 6], 1⟩]⟩
  ]⟩,
  ⟨[3, 4], [
    ⟨1, []⟩,
    ⟨10, [⟨true, [4, 4], 5⟩, ⟨true, [3, 3, 3, 3, 3], 2⟩]⟩
  ]⟩,
  ⟨[3, 5], [
    ⟨1, []⟩,
    ⟨1, [⟨true, [3, 5], 1⟩]⟩
  ]⟩,
  ⟨[3, 6], [
    ⟨1, []⟩,
    ⟨10, [⟨true, [3, 6, 6], 5⟩, ⟨true, [3, 3, 3, 3, 3], 1⟩]⟩
  ]⟩,
  ⟨[4, 5], [
    ⟨1, []⟩,
    ⟨6, [⟨true, [4, 4], 3⟩, ⟨true, [5, 5, 5], 2⟩]⟩
  ]⟩,
  ⟨[4, 6], [
    ⟨1, []⟩,
    ⟨3, [⟨true, [4, 4], 1⟩, ⟨true, [4, 6, 6, 6], 1⟩]⟩
  ]⟩,
  ⟨[5, 6], [
    ⟨1, []⟩,
    ⟨6, [⟨true, [5, 5, 5], 2⟩, ⟨true, [6, 6, 6, 6, 6, 6], 1⟩]⟩
  ]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The order-7 level 2 covers all supports and gates. -/
theorem order7Level2_ok : levelOK 7 1 2 gates7 order7Level2 = true := by
  decide +kernel

/-- Conductor certificates at order 7 and support size 3. -/
def order7Level3 : List Entry := [
  ⟨[2, 3, 4], [
    ⟨1, []⟩,
    ⟨8, [⟨false, [4, 4], 1⟩, ⟨true, [4, 4], 2⟩, ⟨true, [2, 2, 4], 2⟩, ⟨true, [2, 3, 3], 4⟩]⟩
  ]⟩,
  ⟨[2, 3, 5], [
    ⟨1, []⟩,
    ⟨4, [⟨false, [3, 5], 1⟩, ⟨true, [3, 5], 3⟩, ⟨true, [2, 2, 2, 2], 1⟩]⟩
  ]⟩,
  ⟨[2, 3, 6], [
    ⟨1, []⟩,
    ⟨5, [⟨false, [2, 6], 1⟩, ⟨true, [2, 6], 2⟩, ⟨true, [2, 3, 3], 2⟩, ⟨true, [3, 6, 6], 1⟩]⟩
  ]⟩,
  ⟨[2, 4, 5], [
    ⟨1, []⟩,
    ⟨12, [⟨false, [4, 4], 1⟩, ⟨true, [4, 4], 2⟩, ⟨true, [2, 2, 4], 6⟩, ⟨true, [5, 5, 5], 4⟩]⟩
  ]⟩,
  ⟨[2, 4, 6], [
    ⟨1, []⟩,
    ⟨2, [⟨true, [2, 6], 2⟩, ⟨false, [4, 4], 1⟩]⟩
  ]⟩,
  ⟨[2, 5, 6], [
    ⟨1, []⟩,
    ⟨3, [⟨false, [2, 6], 1⟩, ⟨true, [2, 6], 2⟩, ⟨true, [5, 5, 5], 1⟩]⟩
  ]⟩,
  ⟨[3, 4, 5], [
    ⟨1, []⟩,
    ⟨2, [⟨true, [3, 5], 2⟩, ⟨false, [4, 4], 1⟩]⟩
  ]⟩,
  ⟨[3, 4, 6], [
    ⟨1, []⟩,
    ⟨10, [⟨false, [4, 4], 1⟩, ⟨true, [4, 4], 4⟩, ⟨true, [3, 6, 6], 5⟩, ⟨true, [3, 3, 3, 3, 3], 1⟩]⟩
  ]⟩,
  ⟨[3, 5, 6], [
    ⟨1, []⟩,
    ⟨6, [⟨false, [3, 5], 1⟩, ⟨true, [3, 5], 2⟩, ⟨true, [3, 6, 6], 3⟩, ⟨true, [5, 5, 5], 1⟩]⟩
  ]⟩,
  ⟨[4, 5, 6], [
    ⟨1, []⟩,
    ⟨1, [⟨true, [4, 5, 6], 1⟩]⟩
  ]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The order-7 level 3 covers all supports and gates. -/
theorem order7Level3_ok : levelOK 7 1 3 gates7 order7Level3 = true := by
  decide +kernel

/-- Conductor certificates at order 7 and support size 4. -/
def order7Level4 : List Entry := [
  ⟨[2, 3, 4, 5], [
    ⟨1, []⟩,
    ⟨4, [⟨false, [3, 5], 2⟩, ⟨true, [3, 5], 2⟩, ⟨false, [4, 4], 1⟩, ⟨true, [2, 2, 4], 2⟩]⟩
  ]⟩,
  ⟨[2, 3, 4, 6], [
    ⟨1, []⟩,
    ⟨10, [⟨false, [2, 6], 2⟩, ⟨true, [2, 6], 4⟩, ⟨false, [4, 4], 5⟩, ⟨true, [2, 3, 3], 4⟩, ⟨true, [3, 6, 6], 2⟩]⟩
  ]⟩,
  ⟨[2, 3, 5, 6], [
    ⟨1, []⟩,
    ⟨1, [⟨true, [2, 6], 1⟩, ⟨false, [3, 5], 1⟩]⟩
  ]⟩,
  ⟨[2, 4, 5, 6], [
    ⟨1, []⟩,
    ⟨6, [⟨false, [2, 6], 2⟩, ⟨true, [2, 6], 4⟩, ⟨false, [4, 4], 3⟩, ⟨true, [5, 5, 5], 2⟩]⟩
  ]⟩,
  ⟨[3, 4, 5, 6], [
    ⟨1, []⟩,
    ⟨6, [⟨false, [3, 5], 1⟩, ⟨true, [3, 5], 2⟩, ⟨false, [4, 4], 3⟩, ⟨true, [3, 6, 6], 3⟩, ⟨true, [5, 5, 5], 1⟩]⟩
  ]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The order-7 level 4 covers all supports and gates. -/
theorem order7Level4_ok : levelOK 7 1 4 gates7 order7Level4 = true := by
  decide +kernel

/-- Conductor certificates at order 7 and support size 5. -/
def order7Level5 : List Entry := [
  ⟨[2, 3, 4, 5, 6], [
    ⟨1, []⟩,
    ⟨2, [⟨true, [2, 6], 2⟩, ⟨false, [3, 5], 2⟩, ⟨false, [4, 4], 1⟩]⟩
  ]⟩,
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The order-7 level 5 covers all supports and gates. -/
theorem order7Level5_ok : levelOK 7 1 5 gates7 order7Level5 = true := by
  decide +kernel

end Erdos361.Certificates.T1Conductor
