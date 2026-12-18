module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data19_1_4_0 : List Cert := [

]

private theorem check19_1_4_0 :
    checkRows 19 1 (((level 19 1 4).drop 0).take 256) data19_1_4_0 = true := by
  decide +kernel

private def data19_1_4_1 : List Cert := [

]

private theorem check19_1_4_1 :
    checkRows 19 1 (((level 19 1 4).drop 256).take 256) data19_1_4_1 = true := by
  decide +kernel

private def data19_1_4_2 : List Cert := [

]

private theorem check19_1_4_2 :
    checkRows 19 1 (((level 19 1 4).drop 512).take 256) data19_1_4_2 = true := by
  decide +kernel

private def data19_1_4_3 : List Cert := [

]

private theorem check19_1_4_3 :
    checkRows 19 1 (((level 19 1 4).drop 768).take 256) data19_1_4_3 = true := by
  decide +kernel

private def data19_1_4_4 : List Cert := [

]

private theorem check19_1_4_4 :
    checkRows 19 1 (((level 19 1 4).drop 1024).take 96) data19_1_4_4 = true := by
  decide +kernel

private theorem end19_1_4 : (level 19 1 4).drop 1120 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 19, target 1, level 4. -/
theorem cover19_1_4 : Covers 19 1 (level 19 1 4) := by
  have tail5 : Covers 19 1 ((level 19 1 4).drop 1120) := by
    rw [end19_1_4]
    simp [Covers]
  have tail4 := covers_of_segment
    (checkRows_sound (by decide) check19_1_4_4) tail5
  have tail3 := covers_of_segment
    (checkRows_sound (by decide) check19_1_4_3) tail4
  have tail2 := covers_of_segment
    (checkRows_sound (by decide) check19_1_4_2) tail3
  have tail1 := covers_of_segment
    (checkRows_sound (by decide) check19_1_4_1) tail2
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check19_1_4_0) tail1
  simpa only [List.drop_zero] using tail0

end Erdos361.Certificates.Row17Dense
