module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 2857 to 3230 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 2857 to 3230. -/
def certs29_1_l5c7 : List (List Branch) := [
  [.dual 154 [(⟨0, 0, 1, []⟩, 154), (⟨0, 27, 1, []⟩, 154), (⟨0, 28, 1, []⟩, 154), (⟨4, 0, 0, [25, 26, 26, 26, 26, 26, 26]⟩, 14), (⟨4, 0, 0, [25, 25, 25, 25, 26, 26]⟩, 35), (⟨4, 0, 0, [1, 1, 1, 1, 1, 1, 1]⟩, 22)], .strict ⟨3, 28, 3, [1, 1, 1, 1]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [25, 27]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [25, 27]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [25, 27]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨2, 0, 2, [1]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨3, 27, 12, [25]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [25, 27]⟩, .strict ⟨1, 0, 0, [25, 28]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [26, 27]⟩, .strict ⟨1, 0, 0, [26, 27]⟩]
]

/-- The certificates of level 5, parents 2857 to 3230 pass the check. -/
theorem group29_1_l5c7 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 2857).take 374).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c7 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
