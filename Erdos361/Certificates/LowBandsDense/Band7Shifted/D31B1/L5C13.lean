module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 4704 to 5045 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 4704 to 5045. -/
def certs31_1_l5c13 : List (List Branch) := [
  [.dual 34 [(⟨0, 0, 1, []⟩, 34), (⟨0, 29, 1, []⟩, 34), (⟨4, 0, 0, [25, 27, 27, 27, 27, 27, 27, 27]⟩, 4), (⟨4, 0, 0, [25, 25, 25, 25, 25, 27]⟩, 6), (⟨4, 0, 0, [2, 2, 6, 6, 6, 6]⟩, 17)], .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨2, 0, 2, [25, 25, 25, 27, 27, 27]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨2, 0, 2, [25, 25, 25, 27, 27, 27]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨2, 0, 2, [25, 25, 25, 27, 27, 27]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨2, 0, 2, [25, 25, 25, 27, 27, 27]⟩, .strict ⟨3, 29, 12, [25]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 29]⟩, .strict ⟨1, 0, 0, [27, 27]⟩, .strict ⟨1, 0, 0, [27, 27]⟩]
]

/-- The certificates of level 5, parents 4704 to 5045 pass the check. -/
theorem group31_1_l5c13 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 4704).take 342).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c13 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
