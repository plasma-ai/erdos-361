module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 12630 to 13404 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 12630 to 13404. -/
def certs27_9_l5c24 : List (List Branch) := [
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 13, 1, []⟩, 4), (⟨0, 26, 1, []⟩, 4), (⟨4, 0, 0, [11, 11, 25, 25, 25, 25]⟩, 1), (⟨4, 0, 0, [11, 11, 11, 11, 12, 12]⟩, 2)], .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨3, 26, 4, [13]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨2, 0, 2, [13, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩]
]

/-- The certificates of level 5, parents 12630 to 13404 pass the check. -/
theorem group27_9_l5c24 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 12630).take 775).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c24 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
