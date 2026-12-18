module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 10222 to 10555 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 10222 to 10555. -/
def certs31_1_l5c26 : List (List Branch) := [
  [.dual 30 [(⟨0, 0, 1, []⟩, 30), (⟨0, 7, 1, []⟩, 30), (⟨0, 14, 1, []⟩, 30), (⟨4, 0, 0, [21, 21, 28, 28, 28, 28, 28, 28]⟩, 5), (⟨4, 0, 0, [21, 21, 21, 21, 21, 21, 21, 21, 21, 21]⟩, 2), (⟨4, 0, 0, [4, 4, 4, 4, 4, 4]⟩, 5)], .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 7, 3, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 7, 3, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [28, 28]⟩]
]

/-- The certificates of level 5, parents 10222 to 10555 pass the check. -/
theorem group31_1_l5c26 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 10222).take 334).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c26 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
