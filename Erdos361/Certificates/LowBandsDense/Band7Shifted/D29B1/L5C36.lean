module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 17432 to 18134 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 17432 to 18134. -/
def certs29_1_l5c36 : List (List Branch) := [
  [.dual 27 [(⟨0, 0, 1, []⟩, 27), (⟨0, 14, 1, []⟩, 27), (⟨0, 28, 1, []⟩, 27), (⟨4, 0, 0, [13, 27, 27, 27, 27, 27, 27]⟩, 4), (⟨4, 0, 0, [12, 12, 12, 13, 13, 13, 13]⟩, 5), (⟨4, 0, 0, [12, 12, 12, 12, 13, 27]⟩, 3)], .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨3, 14, 4, [12, 12, 12, 27, 27]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [12, 14]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 27, 27, 27]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 27, 27, 27]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [12, 14]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 12, [13]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨3, 28, 11, [14, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 28]⟩]
]

/-- The certificates of level 5, parents 17432 to 18134 pass the check. -/
theorem group29_1_l5c36 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 17432).take 703).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c36 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
