module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 1540 to 2190 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 1540 to 2190. -/
def certs27_9_l5c4 : List (List Branch) := [
  [.dual 80 [(⟨0, 0, 1, []⟩, 80), (⟨0, 13, 1, []⟩, 64), (⟨0, 14, 1, []⟩, 80), (⟨4, 0, 0, [13, 26, 26, 26, 26, 26]⟩, 16), (⟨4, 0, 0, [1, 1, 15, 15, 15, 15]⟩, 20), (⟨4, 0, 0, [1, 1, 1, 1, 1, 1, 1, 1]⟩, 5)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 14, 3, [15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 14, 3, [15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 14, 3, [15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 13, 3, [26, 26, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨3, 14, 3, [15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [26, 26]⟩]
]

/-- The certificates of level 5, parents 1540 to 2190 pass the check. -/
theorem group27_9_l5c4 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 1540).take 651).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
