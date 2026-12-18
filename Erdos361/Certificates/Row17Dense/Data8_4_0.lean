module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data8_4_0_0 : List Cert := [

]

private theorem check8_4_0_0 :
    checkRows 8 4 (((level 8 4 0).drop 0).take 1) data8_4_0_0 = true := by
  decide +kernel

private theorem end8_4_0 : (level 8 4 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 8, target 4, level 0. -/
theorem cover8_4_0 : Covers 8 4 (level 8 4 0) := by
  have tail1 : Covers 8 4 ((level 8 4 0).drop 1) := by
    rw [end8_4_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check8_4_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data8_4_1_0 : List Cert := [

]

private theorem check8_4_1_0 :
    checkRows 8 4 (((level 8 4 1).drop 0).take 4) data8_4_1_0 = true := by
  decide +kernel

private theorem end8_4_1 : (level 8 4 1).drop 4 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 8, target 4, level 1. -/
theorem cover8_4_1 : Covers 8 4 (level 8 4 1) := by
  have tail1 : Covers 8 4 ((level 8 4 1).drop 4) := by
    rw [end8_4_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check8_4_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data8_4_2_0 : List Cert := [

]

private theorem check8_4_2_0 :
    checkRows 8 4 (((level 8 4 2).drop 0).take 4) data8_4_2_0 = true := by
  decide +kernel

private theorem end8_4_2 : (level 8 4 2).drop 4 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 8, target 4, level 2. -/
theorem cover8_4_2 : Covers 8 4 (level 8 4 2) := by
  have tail1 : Covers 8 4 ((level 8 4 2).drop 4) := by
    rw [end8_4_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check8_4_2_0) tail1
  simpa only [List.drop_zero] using tail0

/-- Enumeration above the last level at order 8, target 4, is empty. -/
theorem end8_4 : level 8 4 3 = [] := by decide +kernel

end Erdos361.Certificates.Row17Dense
