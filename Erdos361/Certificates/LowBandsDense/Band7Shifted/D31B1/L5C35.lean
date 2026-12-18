module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 14107 to 14782 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 14107 to 14782. -/
def certs31_1_l5c35 : List (List Branch) := [
  [.dual 32 [(⟨0, 0, 1, []⟩, 32), (⟨0, 18, 1, []⟩, 32), (⟨0, 27, 1, []⟩, 32), (⟨4, 0, 0, [14, 14, 14, 14, 23, 23]⟩, 4), (⟨4, 0, 0, [5, 14, 14, 23, 23, 23]⟩, 8), (⟨4, 0, 0, [5, 5, 5, 5, 5, 5, 5, 5]⟩, 3)], .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨3, 18, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨3, 18, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨3, 18, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨3, 18, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩, .strict ⟨2, 0, 2, [18, 18, 27]⟩, .strict ⟨3, 27, 12, [18]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [23, 27]⟩]
]

/-- The certificates of level 5, parents 14107 to 14782 pass the check. -/
theorem group31_1_l5c35 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 14107).take 676).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c35 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
