module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data18_6_0_0 : List Cert := [

]

private theorem check18_6_0_0 :
    checkRows 18 6 (((level 18 6 0).drop 0).take 1) data18_6_0_0 = true := by
  decide +kernel

private theorem end18_6_0 : (level 18 6 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 18, target 6, level 0. -/
theorem cover18_6_0 : Covers 18 6 (level 18 6 0) := by
  have tail1 : Covers 18 6 ((level 18 6 0).drop 1) := by
    rw [end18_6_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check18_6_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data18_6_1_0 : List Cert := [

]

private theorem check18_6_1_0 :
    checkRows 18 6 (((level 18 6 1).drop 0).take 14) data18_6_1_0 = true := by
  decide +kernel

private theorem end18_6_1 : (level 18 6 1).drop 14 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 18, target 6, level 1. -/
theorem cover18_6_1 : Covers 18 6 (level 18 6 1) := by
  have tail1 : Covers 18 6 ((level 18 6 1).drop 14) := by
    rw [end18_6_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check18_6_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data18_6_2_0 : List Cert := [

]

private theorem check18_6_2_0 :
    checkRows 18 6 (((level 18 6 2).drop 0).take 84) data18_6_2_0 = true := by
  decide +kernel

private theorem end18_6_2 : (level 18 6 2).drop 84 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 18, target 6, level 2. -/
theorem cover18_6_2 : Covers 18 6 (level 18 6 2) := by
  have tail1 : Covers 18 6 ((level 18 6 2).drop 84) := by
    rw [end18_6_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check18_6_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data18_6_3_0 : List Cert := [

]

private theorem check18_6_3_0 :
    checkRows 18 6 (((level 18 6 3).drop 0).take 256) data18_6_3_0 = true := by
  decide +kernel

private def data18_6_3_1 : List Cert := [

]

private theorem check18_6_3_1 :
    checkRows 18 6 (((level 18 6 3).drop 256).take 24) data18_6_3_1 = true := by
  decide +kernel

private theorem end18_6_3 : (level 18 6 3).drop 280 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 18, target 6, level 3. -/
theorem cover18_6_3 : Covers 18 6 (level 18 6 3) := by
  have tail2 : Covers 18 6 ((level 18 6 3).drop 280) := by
    rw [end18_6_3]
    simp [Covers]
  have tail1 := covers_of_segment
    (checkRows_sound (by decide) check18_6_3_1) tail2
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check18_6_3_0) tail1
  simpa only [List.drop_zero] using tail0

end Erdos361.Certificates.Row17Dense
