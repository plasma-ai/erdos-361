module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 10960 to 11644 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 10960 to 11644. -/
def certs29_1_l5c25 : List (List Branch) := [
  [.dual 48 [(⟨0, 0, 1, []⟩, 48), (⟨0, 12, 1, []⟩, 40), (⟨0, 17, 1, []⟩, 48), (⟨4, 0, 0, [12, 24, 24, 24, 24, 24, 24]⟩, 8), (⟨4, 0, 0, [5, 5, 22, 22, 22, 22]⟩, 12), (⟨4, 0, 0, [5, 5, 5, 5, 5, 5, 5, 5]⟩, 3)], .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 17, 3, [22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 12, 3, [22, 22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 17, 3, [22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 17, 3, [22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 12, 3, [22, 22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 17, 3, [22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [24, 24]⟩]
]

/-- The certificates of level 5, parents 10960 to 11644 pass the check. -/
theorem group29_1_l5c25 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 10960).take 685).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c25 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
