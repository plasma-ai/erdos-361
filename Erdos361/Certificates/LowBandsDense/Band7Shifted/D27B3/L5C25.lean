module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 3, level 5, parents 13405 to 14400 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 3, level 5, parents 13405 to 14400. -/
def certs27_3_l5c25 : List (List Branch) := [
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 13, 1, []⟩, 6), (⟨0, 26, 1, []⟩, 6), (⟨4, 0, 0, [14, 14, 14, 14, 14, 14]⟩, 1), (⟨4, 0, 0, [12, 12, 12, 25, 25, 25]⟩, 2)], .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨3, 13, 3, [25, 25, 25, 25, 26]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨3, 13, 3, [25, 25, 25, 25, 26]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [14, 14, 14, 14, 14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨2, 0, 2, [14, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [14, 14, 14, 14, 14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨2, 0, 2, [14, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [14, 14, 14, 14, 14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨2, 0, 2, [14, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [14, 14, 14, 14, 14, 14]⟩, .strict ⟨3, 26, 11, [14]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨2, 0, 2, [14, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩]
]

/-- The certificates of level 5, parents 13405 to 14400 pass the check. -/
theorem group27_3_l5c25 :
    Kernel.checkAll 27 3 5 72 1 72
      (Kernel.lps 27 3 5 false ((((Kernel.level 27 3 5 false 4).drop 13405).take 996).flatMap (Kernel.children 27 3 5 false)))
      certs27_3_l5c25 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
