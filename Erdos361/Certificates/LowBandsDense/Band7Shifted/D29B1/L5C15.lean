module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 6187 to 6593 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 6187 to 6593. -/
def certs29_1_l5c15 : List (List Branch) := [
  [.dual 102 [(⟨0, 0, 1, []⟩, 102), (⟨0, 3, 1, []⟩, 102), (⟨0, 26, 1, []⟩, 102), (⟨4, 0, 0, [20, 23, 23, 23, 23, 23, 23, 23]⟩, 12), (⟨4, 0, 0, [20, 20, 20, 20, 20, 23]⟩, 18), (⟨4, 0, 0, [6, 6, 6, 6, 6, 6]⟩, 17)], .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 3, 3, [6, 6, 6, 6, 26]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [6, 6, 6, 6, 6]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [6, 6, 6, 6, 6]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨3, 26, 4, [20, 20, 20, 20, 20]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [20, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩]
]

/-- The certificates of level 5, parents 6187 to 6593 pass the check. -/
theorem group29_1_l5c15 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 6187).take 407).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c15 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
