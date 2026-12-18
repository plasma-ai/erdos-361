module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data14_2_0_0 : List Cert := [

]

private theorem check14_2_0_0 :
    checkRows 14 2 (((level 14 2 0).drop 0).take 1) data14_2_0_0 = true := by
  decide +kernel

private theorem end14_2_0 : (level 14 2 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 14, target 2, level 0. -/
theorem cover14_2_0 : Covers 14 2 (level 14 2 0) := by
  have tail1 : Covers 14 2 ((level 14 2 0).drop 1) := by
    rw [end14_2_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check14_2_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data14_2_1_0 : List Cert := [

]

private theorem check14_2_1_0 :
    checkRows 14 2 (((level 14 2 1).drop 0).take 10) data14_2_1_0 = true := by
  decide +kernel

private theorem end14_2_1 : (level 14 2 1).drop 10 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 14, target 2, level 1. -/
theorem cover14_2_1 : Covers 14 2 (level 14 2 1) := by
  have tail1 : Covers 14 2 ((level 14 2 1).drop 10) := by
    rw [end14_2_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check14_2_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data14_2_2_0 : List Cert := [

]

private theorem check14_2_2_0 :
    checkRows 14 2 (((level 14 2 2).drop 0).take 40) data14_2_2_0 = true := by
  decide +kernel

private theorem end14_2_2 : (level 14 2 2).drop 40 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 14, target 2, level 2. -/
theorem cover14_2_2 : Covers 14 2 (level 14 2 2) := by
  have tail1 : Covers 14 2 ((level 14 2 2).drop 40) := by
    rw [end14_2_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check14_2_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data14_2_3_0 : List Cert := [
  ⟨2, [([3, 3, 5, 5, 7, 7], 1)]⟩,
  ⟨2, [([3, 3, 12, 12], 1)]⟩,
  ⟨3, [([5, 13, 13, 13], 1)]⟩,
  ⟨2, [([7, 12, 12, 13], 1)]⟩
]

private theorem check14_2_3_0 :
    checkRows 14 2 (((level 14 2 3).drop 0).take 80) data14_2_3_0 = true := by
  decide +kernel

private theorem end14_2_3 : (level 14 2 3).drop 80 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 14, target 2, level 3. -/
theorem cover14_2_3 : Covers 14 2 (level 14 2 3) := by
  have tail1 : Covers 14 2 ((level 14 2 3).drop 80) := by
    rw [end14_2_3]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check14_2_3_0) tail1
  simpa only [List.drop_zero] using tail0

private def data14_2_4_0 : List Cert := [
  ⟨1, [([4, 5, 7], 1)]⟩,
  ⟨1, [([3, 4, 9], 1)]⟩,
  ⟨4, [([4, 4, 4, 4, 7, 7], 1), ([3, 6, 7], 2)]⟩,
  ⟨6, [([3, 3, 3, 7], 2), ([4, 4, 11, 11], 3)]⟩,
  ⟨1, [([3, 6, 7], 1)]⟩,
  ⟨4, [([5, 5, 6], 2), ([6, 6, 9, 9], 1)]⟩,
  ⟨2, [([5, 5, 6], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨6, [([3, 3, 10], 2), ([3, 3, 5, 5, 7, 7], 1), ([5, 5, 10, 10], 2)]⟩,
  ⟨6, [([3, 3, 5, 5, 7, 7], 2), ([5, 5, 12, 12, 12, 12], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨2, [([3, 3, 12, 12], 1)]⟩,
  ⟨4, [([3, 6, 7], 2), ([7, 7, 11, 11, 11, 11], 1)]⟩,
  ⟨1, [([3, 6, 7], 1)]⟩,
  ⟨2, [([6, 6, 9, 9], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨6, [([3, 3, 10], 2), ([7, 7, 10, 10, 12, 12], 2), ([3, 3, 12, 12], 1)]⟩,
  ⟨4, [([7, 7, 11, 11, 11, 11], 1), ([3, 3, 12, 12], 2)]⟩,
  ⟨4, [([9, 9, 9, 9, 11, 11], 1), ([3, 3, 12, 12], 2)]⟩,
  ⟨1, [([4, 5, 7], 1)]⟩,
  ⟨2, [([4, 5, 7], 1), ([4, 13, 13], 1)]⟩,
  ⟨6, [([4, 4, 4, 9, 9], 1), ([4, 13, 13], 3)]⟩,
  ⟨8, [([4, 4, 4, 4, 7, 7], 1), ([4, 13, 13], 4)]⟩,
  ⟨4, [([4, 4, 11, 11], 1), ([4, 13, 13], 2)]⟩,
  ⟨2, [([5, 5, 6], 1), ([6, 12, 12], 1)]⟩,
  ⟨3, [([5, 5, 6], 1), ([5, 13, 13, 13], 1)]⟩,
  ⟨6, [([6, 6, 9, 9], 3), ([5, 13, 13, 13], 2)]⟩,
  ⟨1, [([5, 12, 13], 1)]⟩,
  ⟨3, [([5, 5, 10, 10], 1), ([5, 13, 13, 13], 1)]⟩,
  ⟨1, [([5, 12, 13], 1)]⟩,
  ⟨1, [([5, 12, 13], 1)]⟩,
  ⟨4, [([7, 7, 11, 11, 11, 11], 1), ([6, 12, 12], 2)]⟩,
  ⟨1, [([6, 11, 13], 1)]⟩,
  ⟨4, [([6, 12, 12], 2), ([6, 13, 13, 13, 13], 1)]⟩,
  ⟨4, [([6, 12, 12], 2), ([6, 13, 13, 13, 13], 1)]⟩,
  ⟨1, [([7, 10, 13], 1)]⟩,
  ⟨1, [([7, 11, 12], 1)]⟩,
  ⟨2, [([9, 9, 12], 1)]⟩
]

private theorem check14_2_4_0 :
    checkRows 14 2 (((level 14 2 4).drop 0).take 80) data14_2_4_0 = true := by
  decide +kernel

private theorem end14_2_4 : (level 14 2 4).drop 80 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 14, target 2, level 4. -/
theorem cover14_2_4 : Covers 14 2 (level 14 2 4) := by
  have tail1 : Covers 14 2 ((level 14 2 4).drop 80) := by
    rw [end14_2_4]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check14_2_4_0) tail1
  simpa only [List.drop_zero] using tail0

private def data14_2_5_0 : List Cert := [
  ⟨5, [([4, 6, 6], 2), ([5, 5, 6], 1), ([4, 5, 7], 3)]⟩,
  ⟨4, [([3, 4, 9], 2), ([5, 5, 6], 2), ([6, 6, 9, 9], 1)]⟩,
  ⟨2, [([3, 3, 10], 1), ([4, 5, 7], 2)]⟩,
  ⟨2, [([3, 4, 9], 2), ([5, 5, 10, 10], 1)]⟩,
  ⟨2, [([3, 6, 7], 2), ([4, 4, 11, 11], 1)]⟩,
  ⟨6, [([3, 4, 9], 4), ([4, 6, 6], 2), ([6, 6, 9, 9], 1)]⟩,
  ⟨2, [([3, 3, 10], 1), ([4, 4, 11, 11], 1)]⟩,
  ⟨6, [([3, 6, 7], 4), ([6, 12, 12], 2), ([3, 3, 12, 12], 1)]⟩,
  ⟨4, [([5, 5, 6], 2), ([6, 6, 9, 9], 1), ([3, 3, 12, 12], 2)]⟩,
  ⟨2, [([5, 5, 10, 10], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨2, [([5, 5, 10, 10], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨4, [([3, 6, 7], 2), ([6, 12, 12], 1), ([7, 7, 11, 11, 11, 11], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨2, [([6, 6, 9, 9], 1), ([3, 3, 12, 12], 1)]⟩,
  ⟨2, [([3, 3, 10], 1), ([7, 11, 12], 2)]⟩,
  ⟨4, [([3, 3, 10], 1), ([9, 9, 12], 2), ([3, 3, 12, 12], 1)]⟩,
  ⟨5, [([4, 5, 7], 4), ([5, 13, 13, 13], 1), ([4, 13, 13], 1)]⟩,
  ⟨4, [([5, 5, 6], 2), ([6, 6, 9, 9], 1), ([4, 13, 13], 2)]⟩,
  ⟨4, [([4, 5, 7], 2), ([5, 5, 10, 10], 1), ([4, 13, 13], 2)]⟩,
  ⟨6, [([4, 4, 4, 9, 9], 1), ([5, 5, 10, 10], 3), ([4, 13, 13], 3)]⟩,
  ⟨8, [([4, 4, 11, 11], 2), ([7, 7, 11, 11, 11, 11], 1), ([4, 13, 13], 4)]⟩,
  ⟨4, [([4, 4, 11, 11], 1), ([6, 6, 9, 9], 2), ([4, 13, 13], 2)]⟩,
  ⟨8, [([4, 4, 11, 11], 2), ([7, 7, 11, 11, 11, 11], 1), ([4, 13, 13], 4)]⟩,
  ⟨5, [([5, 5, 6], 2), ([6, 13, 13, 13, 13], 1), ([6, 12, 12], 2), ([5, 12, 13], 1)]⟩,
  ⟨2, [([6, 6, 9, 9], 1), ([5, 12, 13], 2)]⟩,
  ⟨6, [([5, 5, 10, 10], 1), ([7, 10, 13], 2), ([7, 7, 10, 10, 12, 12], 1), ([5, 12, 13], 4)]⟩,
  ⟨4, [([5, 5, 10, 10], 1), ([9, 9, 12], 2), ([5, 12, 13], 2)]⟩,
  ⟨3, [([6, 12, 12], 1), ([7, 11, 12], 1), ([6, 11, 13], 2)]⟩,
  ⟨2, [([9, 9, 12], 1), ([6, 11, 13], 2)]⟩,
  ⟨1, [([7, 11, 12], 1)]⟩,
  ⟨2, [([9, 9, 12], 1)]⟩
]

private theorem check14_2_5_0 :
    checkRows 14 2 (((level 14 2 5).drop 0).take 32) data14_2_5_0 = true := by
  decide +kernel

private theorem end14_2_5 : (level 14 2 5).drop 32 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 14, target 2, level 5. -/
theorem cover14_2_5 : Covers 14 2 (level 14 2 5) := by
  have tail1 : Covers 14 2 ((level 14 2 5).drop 32) := by
    rw [end14_2_5]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check14_2_5_0) tail1
  simpa only [List.drop_zero] using tail0

/-- Enumeration above the last level at order 14, target 2, is empty. -/
theorem end14_2 : level 14 2 6 = [] := by decide +kernel

end Erdos361.Certificates.Row17Dense
