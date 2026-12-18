module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data7_1_0_0 : List Cert := [

]

private theorem check7_1_0_0 :
    checkRows 7 1 (((level 7 1 0).drop 0).take 1) data7_1_0_0 = true := by
  decide +kernel

private theorem end7_1_0 : (level 7 1 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 7, target 1, level 0. -/
theorem cover7_1_0 : Covers 7 1 (level 7 1 0) := by
  have tail1 : Covers 7 1 ((level 7 1 0).drop 1) := by
    rw [end7_1_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check7_1_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data7_1_1_0 : List Cert := [

]

private theorem check7_1_1_0 :
    checkRows 7 1 (((level 7 1 1).drop 0).take 4) data7_1_1_0 = true := by
  decide +kernel

private theorem end7_1_1 : (level 7 1 1).drop 4 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 7, target 1, level 1. -/
theorem cover7_1_1 : Covers 7 1 (level 7 1 1) := by
  have tail1 : Covers 7 1 ((level 7 1 1).drop 4) := by
    rw [end7_1_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check7_1_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data7_1_2_0 : List Cert := [
  ⟨2, [([2, 3, 3], 1)]⟩,
  ⟨2, [([3, 6, 6], 1)]⟩
]

private theorem check7_1_2_0 :
    checkRows 7 1 (((level 7 1 2).drop 0).take 4) data7_1_2_0 = true := by
  decide +kernel

private theorem end7_1_2 : (level 7 1 2).drop 4 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 7, target 1, level 2. -/
theorem cover7_1_2 : Covers 7 1 (level 7 1 2) := by
  have tail1 : Covers 7 1 ((level 7 1 2).drop 4) := by
    rw [end7_1_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check7_1_2_0) tail1
  simpa only [List.drop_zero] using tail0

/-- Enumeration above the last level at order 7, target 1, is empty. -/
theorem end7_1 : level 7 1 3 = [] := by decide +kernel

end Erdos361.Certificates.Row17Dense
