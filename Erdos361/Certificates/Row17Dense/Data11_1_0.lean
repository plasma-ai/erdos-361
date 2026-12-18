module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data11_1_0_0 : List Cert := [

]

private theorem check11_1_0_0 :
    checkRows 11 1 (((level 11 1 0).drop 0).take 1) data11_1_0_0 = true := by
  decide +kernel

private theorem end11_1_0 : (level 11 1 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 11, target 1, level 0. -/
theorem cover11_1_0 : Covers 11 1 (level 11 1 0) := by
  have tail1 : Covers 11 1 ((level 11 1 0).drop 1) := by
    rw [end11_1_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check11_1_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data11_1_1_0 : List Cert := [

]

private theorem check11_1_1_0 :
    checkRows 11 1 (((level 11 1 1).drop 0).take 8) data11_1_1_0 = true := by
  decide +kernel

private theorem end11_1_1 : (level 11 1 1).drop 8 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 11, target 1, level 1. -/
theorem cover11_1_1 : Covers 11 1 (level 11 1 1) := by
  have tail1 : Covers 11 1 ((level 11 1 1).drop 8) := by
    rw [end11_1_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check11_1_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data11_1_2_0 : List Cert := [

]

private theorem check11_1_2_0 :
    checkRows 11 1 (((level 11 1 2).drop 0).take 24) data11_1_2_0 = true := by
  decide +kernel

private theorem end11_1_2 : (level 11 1 2).drop 24 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 11, target 1, level 2. -/
theorem cover11_1_2 : Covers 11 1 (level 11 1 2) := by
  have tail1 : Covers 11 1 ((level 11 1 2).drop 24) := by
    rw [end11_1_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check11_1_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data11_1_3_0 : List Cert := [
  ⟨2, [([2, 5, 5], 1)]⟩,
  ⟨6, [([2, 2, 8], 3), ([5, 5, 5, 8], 2)]⟩,
  ⟨4, [([2, 5, 5], 1), ([5, 9, 9], 2)]⟩,
  ⟨4, [([2, 2, 8], 2), ([7, 8, 8], 1)]⟩,
  ⟨2, [([7, 7, 9], 1)]⟩,
  ⟨4, [([2, 2, 8], 2), ([8, 8, 9, 9], 1)]⟩,
  ⟨3, [([5, 5, 5, 8], 1)]⟩,
  ⟨4, [([3, 5, 5, 5, 5], 1), ([3, 10, 10], 2)]⟩,
  ⟨3, [([3, 3, 3, 7, 7], 1), ([7, 8, 8], 1)]⟩,
  ⟨6, [([3, 3, 3, 7, 7], 1), ([3, 10, 10], 3)]⟩,
  ⟨2, [([3, 10, 10], 1)]⟩,
  ⟨6, [([5, 5, 5, 8], 1), ([5, 9, 9], 3)]⟩,
  ⟨1, [([5, 8, 10], 1)]⟩,
  ⟨4, [([5, 9, 9], 2), ([5, 10, 10, 10, 10], 1)]⟩,
  ⟨4, [([7, 7, 9], 2), ([8, 8, 9, 9], 1)]⟩,
  ⟨4, [([7, 8, 8], 2), ([7, 7, 10, 10], 1)]⟩,
  ⟨2, [([7, 7, 9], 1)]⟩,
  ⟨3, [([8, 8, 8, 10], 1)]⟩
]

private theorem check11_1_3_0 :
    checkRows 11 1 (((level 11 1 3).drop 0).take 32) data11_1_3_0 = true := by
  decide +kernel

private theorem end11_1_3 : (level 11 1 3).drop 32 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 11, target 1, level 3. -/
theorem cover11_1_3 : Covers 11 1 (level 11 1 3) := by
  have tail1 : Covers 11 1 ((level 11 1 3).drop 32) := by
    rw [end11_1_3]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check11_1_3_0) tail1
  simpa only [List.drop_zero] using tail0

private def data11_1_4_0 : List Cert := [
  ⟨1, [([3, 4, 5], 1)]⟩,
  ⟨1, [([2, 3, 7], 1)]⟩,
  ⟨6, [([2, 2, 8], 3), ([5, 5, 5, 8], 2)]⟩,
  ⟨12, [([2, 2, 8], 6), ([3, 3, 3, 7, 7], 4), ([7, 8, 8], 3)]⟩,
  ⟨4, [([2, 5, 5], 1), ([5, 9, 9], 2)]⟩,
  ⟨2, [([7, 7, 9], 1)]⟩,
  ⟨2, [([2, 2, 8], 1), ([5, 9, 9], 1)]⟩,
  ⟨2, [([2, 2, 8], 1), ([7, 7, 9], 1)]⟩,
  ⟨2, [([3, 4, 5], 1), ([3, 10, 10], 1)]⟩,
  ⟨6, [([3, 3, 3, 7, 7], 1), ([3, 10, 10], 3)]⟩,
  ⟨6, [([5, 5, 5, 8], 2), ([3, 10, 10], 3)]⟩,
  ⟨6, [([3, 3, 3, 7, 7], 1), ([7, 8, 8], 3), ([3, 10, 10], 3)]⟩,
  ⟨1, [([4, 9, 10], 1)]⟩,
  ⟨1, [([4, 9, 10], 1)]⟩,
  ⟨1, [([5, 8, 10], 1)]⟩,
  ⟨6, [([7, 7, 9], 3), ([8, 8, 8, 10], 2)]⟩
]

private theorem check11_1_4_0 :
    checkRows 11 1 (((level 11 1 4).drop 0).take 16) data11_1_4_0 = true := by
  decide +kernel

private theorem end11_1_4 : (level 11 1 4).drop 16 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 11, target 1, level 4. -/
theorem cover11_1_4 : Covers 11 1 (level 11 1 4) := by
  have tail1 : Covers 11 1 ((level 11 1 4).drop 16) := by
    rw [end11_1_4]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check11_1_4_0) tail1
  simpa only [List.drop_zero] using tail0

/-- Enumeration above the last level at order 11, target 1, is empty. -/
theorem end11_1 : level 11 1 5 = [] := by decide +kernel

end Erdos361.Certificates.Row17Dense
