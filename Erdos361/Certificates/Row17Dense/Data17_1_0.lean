module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data17_1_0_0 : List Cert := [

]

private theorem check17_1_0_0 :
    checkRows 17 1 (((level 17 1 0).drop 0).take 1) data17_1_0_0 = true := by
  decide +kernel

private theorem end17_1_0 : (level 17 1 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 17, target 1, level 0. -/
theorem cover17_1_0 : Covers 17 1 (level 17 1 0) := by
  have tail1 : Covers 17 1 ((level 17 1 0).drop 1) := by
    rw [end17_1_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check17_1_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data17_1_1_0 : List Cert := [

]

private theorem check17_1_1_0 :
    checkRows 17 1 (((level 17 1 1).drop 0).take 14) data17_1_1_0 = true := by
  decide +kernel

private theorem end17_1_1 : (level 17 1 1).drop 14 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 17, target 1, level 1. -/
theorem cover17_1_1 : Covers 17 1 (level 17 1 1) := by
  have tail1 : Covers 17 1 ((level 17 1 1).drop 14) := by
    rw [end17_1_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check17_1_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data17_1_2_0 : List Cert := [

]

private theorem check17_1_2_0 :
    checkRows 17 1 (((level 17 1 2).drop 0).take 84) data17_1_2_0 = true := by
  decide +kernel

private theorem end17_1_2 : (level 17 1 2).drop 84 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 17, target 1, level 2. -/
theorem cover17_1_2 : Covers 17 1 (level 17 1 2) := by
  have tail1 : Covers 17 1 ((level 17 1 2).drop 84) := by
    rw [end17_1_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check17_1_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data17_1_3_0 : List Cert := [

]

private theorem check17_1_3_0 :
    checkRows 17 1 (((level 17 1 3).drop 0).take 256) data17_1_3_0 = true := by
  decide +kernel

private def data17_1_3_1 : List Cert := [

]

private theorem check17_1_3_1 :
    checkRows 17 1 (((level 17 1 3).drop 256).take 24) data17_1_3_1 = true := by
  decide +kernel

private theorem end17_1_3 : (level 17 1 3).drop 280 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 17, target 1, level 3. -/
theorem cover17_1_3 : Covers 17 1 (level 17 1 3) := by
  have tail2 : Covers 17 1 ((level 17 1 3).drop 280) := by
    rw [end17_1_3]
    simp [Covers]
  have tail1 := covers_of_segment
    (checkRows_sound (by decide) check17_1_3_1) tail2
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check17_1_3_0) tail1
  simpa only [List.drop_zero] using tail0

end Erdos361.Certificates.Row17Dense
