module

public import Erdos361.Certificates.Row17Dense.Sound

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def data18_6_4_0 : List Cert := [

]

private theorem check18_6_4_0 :
    checkRows 18 6 (((level 18 6 4).drop 0).take 256) data18_6_4_0 = true := by
  decide +kernel

private def data18_6_4_1 : List Cert := [
  ⟨12, [([5, 5, 5, 9], 2), ([5, 5, 17, 17, 17, 17], 3)]⟩
]

private theorem check18_6_4_1 :
    checkRows 18 6 (((level 18 6 4).drop 256).take 256) data18_6_4_1 = true := by
  decide +kernel

private def data18_6_4_2 : List Cert := [

]

private theorem check18_6_4_2 :
    checkRows 18 6 (((level 18 6 4).drop 512).take 48) data18_6_4_2 = true := by
  decide +kernel

private theorem end18_6_4 : (level 18 6 4).drop 560 = [] := by decide +kernel

/-- Certified dense-prefix supports at order 18, target 6, level 4. -/
theorem cover18_6_4 : Covers 18 6 (level 18 6 4) := by
  have tail3 : Covers 18 6 ((level 18 6 4).drop 560) := by
    rw [end18_6_4]
    simp [Covers]
  have tail2 := covers_of_segment
    (checkRows_sound (by decide) check18_6_4_2) tail3
  have tail1 := covers_of_segment
    (checkRows_sound (by decide) check18_6_4_1) tail2
  have tail0 := covers_of_segment
    (checkRows_sound (by decide) check18_6_4_0) tail1
  simpa only [List.drop_zero] using tail0

end Erdos361.Certificates.Row17Dense
