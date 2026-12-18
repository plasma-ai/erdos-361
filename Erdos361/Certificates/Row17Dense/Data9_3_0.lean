module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data9_3_0_0 : List Cert := [

]

private theorem check9_3_0_0 :
    checkRows 9 3 (((level 9 3 0).drop 0).take 1) data9_3_0_0 = true := by
  decide +kernel

private theorem end9_3_0 : (level 9 3 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 9, target 3, level 0. -/
theorem cover9_3_0 : Covers 9 3 (level 9 3 0) := by
  have tail1 : Covers 9 3 ((level 9 3 0).drop 1) := by
    rw [end9_3_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check9_3_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data9_3_1_0 : List Cert := [

]

private theorem check9_3_1_0 :
    checkRows 9 3 (((level 9 3 1).drop 0).take 6) data9_3_1_0 = true := by
  decide +kernel

private theorem end9_3_1 : (level 9 3 1).drop 6 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 9, target 3, level 1. -/
theorem cover9_3_1 : Covers 9 3 (level 9 3 1) := by
  have tail1 : Covers 9 3 ((level 9 3 1).drop 6) := by
    rw [end9_3_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check9_3_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data9_3_2_0 : List Cert := [

]

private theorem check9_3_2_0 :
    checkRows 9 3 (((level 9 3 2).drop 0).take 12) data9_3_2_0 = true := by
  decide +kernel

private theorem end9_3_2 : (level 9 3 2).drop 12 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 9, target 3, level 2. -/
theorem cover9_3_2 : Covers 9 3 (level 9 3 2) := by
  have tail1 : Covers 9 3 ((level 9 3 2).drop 12) := by
    rw [end9_3_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check9_3_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data9_3_3_0 : List Cert := [
  ⟨2, [([5, 8, 8], 1)]⟩,
  ⟨4, [([2, 2, 4, 4], 1), ([2, 5, 5], 2)]⟩,
  ⟨4, [([2, 2, 8], 2), ([5, 8, 8], 1)]⟩,
  ⟨2, [([2, 2, 8], 1)]⟩
]

private theorem check9_3_3_0 :
    checkRows 9 3 (((level 9 3 3).drop 0).take 8) data9_3_3_0 = true := by
  decide +kernel

private theorem end9_3_3 : (level 9 3 3).drop 8 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 9, target 3, level 3. -/
theorem cover9_3_3 : Covers 9 3 (level 9 3 3) := by
  have tail1 : Covers 9 3 ((level 9 3 3).drop 8) := by
    rw [end9_3_3]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check9_3_3_0) tail1
  simpa only [List.drop_zero] using tail0

/-- Enumeration above the last level at order 9, target 3, is empty. -/
theorem end9_3 : level 9 3 4 = [] := by decide +kernel

end Erdos361.Certificates.Row17Dense
