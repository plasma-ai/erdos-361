module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 1073 to 1539 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 1073 to 1539. -/
def certs27_9_l5c3 : List (List Branch) := [
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 7, 1, []⟩, 4), (⟨0, 14, 1, []⟩, 4), (⟨4, 0, 0, [8, 8, 8, 8, 21, 21]⟩, 2), (⟨4, 0, 0, [1, 1, 1, 1, 8, 8]⟩, 1)], .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 7, 3, [21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 7, 3, [21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 14, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩]
]

/-- The certificates of level 5, parents 1073 to 1539 pass the check. -/
theorem group27_9_l5c3 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 1073).take 467).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c3 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
