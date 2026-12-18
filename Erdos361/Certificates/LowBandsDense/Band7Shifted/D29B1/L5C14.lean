module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 5838 to 6186 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 5838 to 6186. -/
def certs29_1_l5c14 : List (List Branch) := [
  [.dual 154 [(⟨0, 0, 1, []⟩, 154), (⟨0, 3, 1, []⟩, 154), (⟨0, 16, 1, []⟩, 154), (⟨4, 0, 0, [13, 13, 13, 13, 13, 13, 13]⟩, 22), (⟨4, 0, 0, [6, 19, 19, 19, 19, 19, 19]⟩, 14), (⟨4, 0, 0, [6, 6, 6, 6, 19, 19]⟩, 35)], .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨3, 16, 4, [6, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 16]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨3, 3, 3, [6, 16, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨3, 16, 4, [6, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 16]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨2, 0, 2, [6, 6, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨3, 16, 4, [6, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 16]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨2, 0, 2, [6, 6, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨3, 16, 4, [6, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 6]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [6, 16]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [13, 13]⟩, .strict ⟨1, 0, 0, [19, 19]⟩]
]

/-- The certificates of level 5, parents 5838 to 6186 pass the check. -/
theorem group29_1_l5c14 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 5838).take 349).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c14 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
