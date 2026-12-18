module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 13207 to 13673 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 13207 to 13673. -/
def certs29_1_l5c29 : List (List Branch) := [
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨0, 13, 1, []⟩, 7), (⟨0, 26, 1, []⟩, 7), (⟨4, 0, 0, [23, 23, 23, 23, 23, 23, 23]⟩, 1), (⟨4, 0, 0, [7, 7, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨4, 0, 0, [7, 7, 7, 7, 7, 10]⟩, 1)], .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 26]⟩]
]

/-- The certificates of level 5, parents 13207 to 13673 pass the check. -/
theorem group29_1_l5c29 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 13207).take 467).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c29 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
