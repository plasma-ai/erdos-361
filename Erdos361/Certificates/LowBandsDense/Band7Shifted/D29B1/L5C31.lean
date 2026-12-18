module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 14237 to 14831 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 14237 to 14831. -/
def certs29_1_l5c31 : List (List Branch) := [
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 9, 1, []⟩, 4), (⟨0, 19, 1, []⟩, 4), (⟨4, 0, 0, [8, 8, 18, 18, 18, 18]⟩, 1), (⟨4, 0, 0, [8, 8, 8, 8, 28, 28]⟩, 2)], .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 19, 4, [8, 8, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 19, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 19]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 19, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [8, 8, 18, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 19, 4, [8, 8, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 19, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 19]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 9, 3, [18, 18, 18, 18, 19, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [18, 18]⟩, .strict ⟨1, 0, 0, [28, 28]⟩]
]

/-- The certificates of level 5, parents 14237 to 14831 pass the check. -/
theorem group29_1_l5c31 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 14237).take 595).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c31 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
