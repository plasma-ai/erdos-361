module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 3, level 5, parents 0 to 319 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 3, level 5, parents 0 to 319. -/
def certs27_3_l5c0 : List (List Branch) := [
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 1, 1, []⟩, 4), (⟨0, 2, 1, []⟩, 4), (⟨4, 0, 0, [4, 4, 4, 4, 5, 5]⟩, 1), (⟨4, 0, 0, [3, 3, 5, 5, 5, 5]⟩, 2)], .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨3, 2, 3, [4, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨3, 1, 3, []⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨3, 2, 3, [4, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [3, 3]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [4, 4]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, .strict ⟨1, 0, 0, [5, 5]⟩]
]

/-- The certificates of level 5, parents 0 to 319 pass the check. -/
theorem group27_3_l5c0 :
    Kernel.checkAll 27 3 5 72 1 72
      (Kernel.lps 27 3 5 false ((((Kernel.level 27 3 5 false 4).drop 0).take 320).flatMap (Kernel.children 27 3 5 false)))
      certs27_3_l5c0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
