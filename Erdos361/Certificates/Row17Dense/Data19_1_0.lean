module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data19_1_0_0 : List Cert := [

]

private theorem check19_1_0_0 :
    checkRows 19 1 (((level 19 1 0).drop 0).take 1) data19_1_0_0 = true := by
  decide +kernel

private theorem end19_1_0 : (level 19 1 0).drop 1 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 19, target 1, level 0. -/
theorem cover19_1_0 : Covers 19 1 (level 19 1 0) := by
  have tail1 : Covers 19 1 ((level 19 1 0).drop 1) := by
    rw [end19_1_0]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check19_1_0_0) tail1
  simpa only [List.drop_zero] using tail0

private def data19_1_1_0 : List Cert := [

]

private theorem check19_1_1_0 :
    checkRows 19 1 (((level 19 1 1).drop 0).take 16) data19_1_1_0 = true := by
  decide +kernel

private theorem end19_1_1 : (level 19 1 1).drop 16 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 19, target 1, level 1. -/
theorem cover19_1_1 : Covers 19 1 (level 19 1 1) := by
  have tail1 : Covers 19 1 ((level 19 1 1).drop 16) := by
    rw [end19_1_1]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check19_1_1_0) tail1
  simpa only [List.drop_zero] using tail0

private def data19_1_2_0 : List Cert := [

]

private theorem check19_1_2_0 :
    checkRows 19 1 (((level 19 1 2).drop 0).take 112) data19_1_2_0 = true := by
  decide +kernel

private theorem end19_1_2 : (level 19 1 2).drop 112 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 19, target 1, level 2. -/
theorem cover19_1_2 : Covers 19 1 (level 19 1 2) := by
  have tail1 : Covers 19 1 ((level 19 1 2).drop 112) := by
    rw [end19_1_2]
    simp [Covers]
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check19_1_2_0) tail1
  simpa only [List.drop_zero] using tail0

private def data19_1_3_0 : List Cert := [

]

private theorem check19_1_3_0 :
    checkRows 19 1 (((level 19 1 3).drop 0).take 256) data19_1_3_0 = true := by
  decide +kernel

private def data19_1_3_1 : List Cert := [

]

private theorem check19_1_3_1 :
    checkRows 19 1 (((level 19 1 3).drop 256).take 192) data19_1_3_1 = true := by
  decide +kernel

private theorem end19_1_3 : (level 19 1 3).drop 448 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 19, target 1, level 3. -/
theorem cover19_1_3 : Covers 19 1 (level 19 1 3) := by
  have tail2 : Covers 19 1 ((level 19 1 3).drop 448) := by
    rw [end19_1_3]
    simp [Covers]
  have tail1 := covers_of_segment
    (checkRows_sound (by decide) check19_1_3_1) tail2
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check19_1_3_0) tail1
  simpa only [List.drop_zero] using tail0

end Erdos361.Certificates.Row17Dense
