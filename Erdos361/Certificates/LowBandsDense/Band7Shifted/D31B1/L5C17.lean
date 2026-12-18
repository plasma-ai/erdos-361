module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 6351 to 6981 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 6351 to 6981. -/
def certs31_1_l5c17 : List (List Branch) := [
  [.dual 110 [(⟨0, 0, 1, []⟩, 110), (⟨0, 29, 1, []⟩, 110), (⟨0, 30, 1, []⟩, 88), (⟨4, 0, 0, [27, 28, 28, 28, 28, 28, 28]⟩, 10), (⟨4, 0, 0, [27, 27, 27, 27, 28, 28]⟩, 25), (⟨4, 0, 0, [2, 2, 2, 2, 2, 30]⟩, 22)], .strict ⟨3, 30, 3, [2, 2]⟩, .strict ⟨3, 29, 3, [2, 2, 2, 2, 30]⟩, .strict ⟨3, 30, 3, [2, 2]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [27, 29]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨1, 0, 0, [2, 30]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨1, 0, 0, [2, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [27, 29]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨2, 0, 2, [2, 30]⟩, .strict ⟨2, 0, 2, [2, 30]⟩, .strict ⟨2, 0, 2, [2, 30]⟩, .strict ⟨2, 0, 2, [2, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [27, 29]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨2, 0, 2, [2, 30]⟩, .strict ⟨1, 0, 0, [2, 30]⟩, .strict ⟨2, 0, 2, [2, 30]⟩, .strict ⟨1, 0, 0, [2, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [27, 29]⟩, .strict ⟨1, 0, 0, [27, 30]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [28, 29]⟩, .strict ⟨1, 0, 0, [28, 29]⟩]
]

/-- The certificates of level 5, parents 6351 to 6981 pass the check. -/
theorem group31_1_l5c17 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 6351).take 631).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c17 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
