module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data13_1_0_0 : List Cert := [

]

private theorem check13_1_0_0 :
    checkRows 13 1 (((level 13 1 0).drop 0).take 1) data13_1_0_0 = true := by
  decide +kernel

private theorem end13_1_0 : (level 13 1 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 13, target 1, level 0. -/
theorem cover13_1_0 : Covers 13 1 (level 13 1 0) := by
  have tail1 : Covers 13 1 ((level 13 1 0).drop 1) := by
    rw [end13_1_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check13_1_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data13_1_1_0 : List Cert := [

]

private theorem check13_1_1_0 :
    checkRows 13 1 (((level 13 1 1).drop 0).take 10) data13_1_1_0 = true := by
  decide +kernel

private theorem end13_1_1 : (level 13 1 1).drop 10 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 13, target 1, level 1. -/
theorem cover13_1_1 : Covers 13 1 (level 13 1 1) := by
  have tail1 : Covers 13 1 ((level 13 1 1).drop 10) := by
    rw [end13_1_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check13_1_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data13_1_2_0 : List Cert := [

]

private theorem check13_1_2_0 :
    checkRows 13 1 (((level 13 1 2).drop 0).take 40) data13_1_2_0 = true := by
  decide +kernel

private theorem end13_1_2 : (level 13 1 2).drop 40 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 13, target 1, level 2. -/
theorem cover13_1_2 : Covers 13 1 (level 13 1 2) := by
  have tail1 : Covers 13 1 ((level 13 1 2).drop 40) := by
    rw [end13_1_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check13_1_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data13_1_3_0 : List Cert := [
  ⟨2, [([3, 3, 4, 4], 1)]⟩,
  ⟨2, [([2, 6, 6], 1)]⟩,
  ⟨2, [([4, 4, 6], 1)]⟩,
  ⟨2, [([2, 6, 6], 1)]⟩,
  ⟨2, [([4, 5, 5], 1)]⟩,
  ⟨2, [([4, 4, 6], 1)]⟩,
  ⟨2, [([3, 12, 12], 1)]⟩,
  ⟨1, [([3, 5, 6], 1)]⟩,
  ⟨2, [([3, 12, 12], 1)]⟩,
  ⟨2, [([3, 12, 12], 1)]⟩,
  ⟨2, [([4, 4, 6], 1)]⟩,
  ⟨6, [([4, 5, 5], 3), ([4, 12, 12, 12], 2)]⟩,
  ⟨2, [([4, 6, 6, 11], 1)]⟩,
  ⟨3, [([4, 4, 6], 1), ([4, 12, 12, 12], 1)]⟩,
  ⟨1, [([4, 11, 12], 1)]⟩,
  ⟨4, [([5, 5, 5, 6, 6], 1), ([5, 12, 12, 12, 12], 1)]⟩,
  ⟨2, [([6, 11, 11, 12], 1)]⟩
]

private theorem check13_1_3_0 :
    checkRows 13 1 (((level 13 1 3).drop 0).take 80) data13_1_3_0 = true := by
  decide +kernel

private theorem end13_1_3 : (level 13 1 3).drop 80 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 13, target 1, level 3. -/
theorem cover13_1_3 : Covers 13 1 (level 13 1 3) := by
  have tail1 : Covers 13 1 ((level 13 1 3).drop 80) := by
    rw [end13_1_3]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check13_1_3_0) tail1
  simpa only [List.drop_zero] using tail0

private def data13_1_4_0 : List Cert := [
  ⟨4, [([3, 3, 4, 4], 1), ([4, 5, 5], 2)]⟩,
  ⟨4, [([4, 4, 6], 2), ([2, 6, 6], 1)]⟩,
  ⟨2, [([3, 3, 8], 1), ([2, 4, 8], 1)]⟩,
  ⟨1, [([2, 3, 9], 1)]⟩,
  ⟨1, [([3, 5, 6], 1)]⟩,
  ⟨6, [([2, 2, 2, 8], 2), ([3, 3, 8], 3)]⟩,
  ⟨6, [([2, 2, 10], 3), ([3, 3, 3, 5], 2), ([5, 5, 10, 10, 10], 1)]⟩,
  ⟨1, [([2, 3, 9], 1)]⟩,
  ⟨4, [([2, 2, 10], 2), ([3, 6, 6, 6, 6], 1)]⟩,
  ⟨2, [([2, 2, 10], 1), ([3, 3, 8], 1)]⟩,
  ⟨4, [([4, 4, 6], 2), ([2, 6, 6], 1)]⟩,
  ⟨1, [([2, 4, 8], 1)]⟩,
  ⟨4, [([4, 5, 5], 1), ([5, 11, 11], 2)]⟩,
  ⟨4, [([4, 4, 6], 2), ([2, 6, 6], 1)]⟩,
  ⟨4, [([4, 4, 6], 2), ([2, 6, 6], 1)]⟩,
  ⟨1, [([2, 4, 8], 1)]⟩,
  ⟨18, [([2, 2, 10], 9), ([5, 5, 5, 6, 6], 4), ([5, 5, 10, 10, 10], 3)]⟩,
  ⟨2, [([2, 6, 6], 1), ([5, 11, 11], 1)]⟩,
  ⟨6, [([2, 2, 10], 3), ([5, 5, 10, 10, 10], 1)]⟩,
  ⟨6, [([2, 2, 2, 8], 2), ([5, 11, 11], 3)]⟩,
  ⟨2, [([2, 2, 10], 1), ([5, 11, 11], 1)]⟩,
  ⟨2, [([2, 2, 10], 1), ([6, 10, 11], 1)]⟩,
  ⟨2, [([4, 4, 6], 1), ([3, 5, 6], 1)]⟩,
  ⟨8, [([3, 3, 8], 4), ([4, 5, 5], 4), ([4, 4, 8, 8, 8, 8], 1)]⟩,
  ⟨2, [([4, 5, 5], 1), ([3, 12, 12], 1)]⟩,
  ⟨2, [([4, 4, 6], 1), ([3, 6, 9, 9], 1)]⟩,
  ⟨2, [([4, 4, 6], 1), ([3, 12, 12], 1)]⟩,
  ⟨4, [([3, 3, 8], 1), ([3, 12, 12], 2)]⟩,
  ⟨6, [([3, 3, 3, 9, 9], 1), ([3, 12, 12], 3)]⟩,
  ⟨1, [([3, 5, 6], 1)]⟩,
  ⟨2, [([3, 5, 6], 1), ([3, 12, 12], 1)]⟩,
  ⟨6, [([3, 3, 8], 3), ([5, 5, 10, 10, 10], 2)]⟩,
  ⟨4, [([3, 3, 8], 1), ([3, 12, 12], 2)]⟩,
  ⟨6, [([5, 5, 10, 10, 10], 2), ([3, 12, 12], 3)]⟩,
  ⟨2, [([3, 6, 9, 9], 1), ([3, 12, 12], 1)]⟩,
  ⟨4, [([3, 6, 6, 6, 6], 1), ([3, 12, 12], 2)]⟩,
  ⟨4, [([3, 3, 8], 1), ([3, 12, 12], 2)]⟩,
  ⟨4, [([3, 3, 8], 1), ([3, 12, 12], 2)]⟩,
  ⟨2, [([4, 4, 6], 1), ([5, 11, 11], 1)]⟩,
  ⟨3, [([4, 4, 6], 1), ([5, 5, 5, 6, 6], 1), ([4, 12, 12, 12], 1)]⟩,
  ⟨4, [([4, 4, 8, 8, 8, 8], 1), ([5, 11, 11], 2)]⟩,
  ⟨12, [([4, 5, 5], 2), ([4, 4, 8, 8, 8, 8], 3), ([4, 12, 12, 12], 4)]⟩,
  ⟨1, [([4, 11, 12], 1)]⟩,
  ⟨2, [([4, 6, 6, 11], 1)]⟩,
  ⟨3, [([6, 6, 6, 9], 1), ([4, 12, 12, 12], 1)]⟩,
  ⟨1, [([4, 11, 12], 1)]⟩,
  ⟨12, [([4, 4, 8, 8, 8, 8], 3), ([4, 12, 12, 12], 4)]⟩,
  ⟨1, [([4, 11, 12], 1)]⟩,
  ⟨1, [([4, 11, 12], 1)]⟩,
  ⟨4, [([5, 5, 10, 10, 10], 1), ([5, 11, 11], 2)]⟩,
  ⟨1, [([5, 10, 12], 1)]⟩,
  ⟨4, [([5, 11, 11], 2), ([5, 12, 12, 12, 12], 1)]⟩,
  ⟨1, [([5, 10, 12], 1)]⟩,
  ⟨4, [([5, 11, 11], 2), ([5, 12, 12, 12, 12], 1)]⟩,
  ⟨1, [([5, 10, 12], 1)]⟩,
  ⟨1, [([6, 9, 12], 1)]⟩,
  ⟨1, [([6, 10, 11], 1)]⟩,
  ⟨2, [([8, 8, 11], 1)]⟩
]

private theorem check13_1_4_0 :
    checkRows 13 1 (((level 13 1 4).drop 0).take 80) data13_1_4_0 = true := by
  decide +kernel

private theorem end13_1_4 : (level 13 1 4).drop 80 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 13, target 1, level 4. -/
theorem cover13_1_4 : Covers 13 1 (level 13 1 4) := by
  have tail1 : Covers 13 1 ((level 13 1 4).drop 80) := by
    rw [end13_1_4]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check13_1_4_0) tail1
  simpa only [List.drop_zero] using tail0

private def data13_1_5_0 : List Cert := [
  ⟨5, [([4, 4, 6], 2), ([4, 5, 5], 1), ([3, 5, 6], 3)]⟩,
  ⟨2, [([3, 3, 8], 1), ([4, 5, 5], 1), ([2, 4, 8], 1)]⟩,
  ⟨2, [([4, 4, 6], 1), ([2, 3, 9], 2)]⟩,
  ⟨3, [([2, 4, 8], 2), ([3, 3, 8], 1), ([2, 3, 9], 1)]⟩,
  ⟨6, [([2, 2, 10], 3), ([3, 5, 6], 4), ([5, 5, 10, 10, 10], 1)]⟩,
  ⟨6, [([2, 2, 10], 3), ([3, 3, 8], 3), ([5, 5, 10, 10, 10], 1)]⟩,
  ⟨8, [([2, 2, 10], 4), ([3, 6, 6, 6, 6], 1), ([3, 6, 9, 9], 4)]⟩,
  ⟨2, [([2, 2, 10], 1), ([3, 3, 8], 1), ([8, 9, 10], 1)]⟩,
  ⟨4, [([4, 4, 6], 2), ([2, 6, 6], 1), ([5, 11, 11], 2)]⟩,
  ⟨2, [([2, 4, 8], 2), ([5, 11, 11], 1)]⟩,
  ⟨4, [([4, 4, 6], 2), ([2, 6, 6], 1)]⟩,
  ⟨1, [([2, 4, 8], 1)]⟩,
  ⟨6, [([2, 2, 10], 3), ([5, 5, 10, 10, 10], 1), ([5, 11, 11], 3)]⟩,
  ⟨6, [([2, 2, 10], 3), ([5, 5, 10, 10, 10], 1), ([5, 11, 11], 3)]⟩,
  ⟨5, [([2, 2, 10], 2), ([2, 6, 6], 1), ([6, 10, 11], 3)]⟩,
  ⟨2, [([2, 2, 10], 1), ([8, 8, 11], 1)]⟩,
  ⟨2, [([4, 4, 6], 1), ([3, 5, 6], 1), ([3, 12, 12], 1)]⟩,
  ⟨16, [([3, 3, 8], 4), ([4, 5, 5], 8), ([4, 4, 8, 8, 8, 8], 3), ([3, 12, 12], 8)]⟩,
  ⟨2, [([4, 4, 6], 1), ([3, 6, 9, 9], 1), ([3, 12, 12], 1)]⟩,
  ⟨16, [([3, 3, 8], 4), ([4, 4, 8, 8, 8, 8], 3), ([3, 12, 12], 8)]⟩,
  ⟨6, [([3, 5, 6], 2), ([5, 5, 10, 10, 10], 2), ([3, 12, 12], 3)]⟩,
  ⟨12, [([3, 3, 8], 3), ([5, 5, 10, 10, 10], 4), ([3, 12, 12], 6)]⟩,
  ⟨9, [([3, 6, 6, 6, 6], 1), ([6, 9, 12], 1), ([3, 6, 9, 9], 4), ([3, 12, 12], 4)]⟩,
  ⟨4, [([3, 3, 8], 1), ([8, 9, 10], 3), ([3, 12, 12], 2)]⟩,
  ⟨4, [([4, 4, 6], 2), ([5, 11, 11], 2), ([5, 12, 12, 12, 12], 1)]⟩,
  ⟨8, [([4, 4, 8, 8, 8, 8], 2), ([5, 12, 12, 12, 12], 1), ([5, 11, 11], 2), ([4, 11, 12], 4)]⟩,
  ⟨3, [([6, 9, 12], 1), ([4, 6, 6, 11], 1), ([4, 11, 12], 2)]⟩,
  ⟨1, [([4, 11, 12], 1)]⟩,
  ⟨3, [([5, 11, 11], 1), ([6, 10, 11], 1), ([5, 10, 12], 2)]⟩,
  ⟨2, [([8, 8, 11], 1), ([5, 10, 12], 2)]⟩,
  ⟨1, [([6, 10, 11], 1)]⟩,
  ⟨2, [([8, 8, 11], 1)]⟩
]

private theorem check13_1_5_0 :
    checkRows 13 1 (((level 13 1 5).drop 0).take 32) data13_1_5_0 = true := by
  decide +kernel

private theorem end13_1_5 : (level 13 1 5).drop 32 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 13, target 1, level 5. -/
theorem cover13_1_5 : Covers 13 1 (level 13 1 5) := by
  have tail1 : Covers 13 1 ((level 13 1 5).drop 32) := by
    rw [end13_1_5]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check13_1_5_0) tail1
  simpa only [List.drop_zero] using tail0

/-- Enumeration above the last level at order 13, target 1, is empty. -/
theorem end13_1 : level 13 1 6 = [] := by decide +kernel

end Erdos361.Certificates.Row17Dense
