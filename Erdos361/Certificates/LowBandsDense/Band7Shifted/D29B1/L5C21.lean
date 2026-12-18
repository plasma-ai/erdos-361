module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 8955 to 9511 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 8955 to 9511. -/
def certs29_1_l5c21 : List (List Branch) := [
  [.dual 9 [(⟨0, 0, 1, []⟩, 9), (⟨0, 11, 1, []⟩, 9), (⟨0, 22, 1, []⟩, 9), (⟨4, 0, 0, [15, 15, 15, 26, 26, 26]⟩, 3), (⟨4, 0, 0, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 11, 3, [26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 11, 3, [26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [26, 26]⟩]
]

/-- The certificates of level 5, parents 8955 to 9511 pass the check. -/
theorem group29_1_l5c21 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 8955).take 557).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c21 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
