module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 9, level 5, parents 11222 to 11920 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 9, level 5, parents 11222 to 11920. -/
def certs27_9_l5c22 : List (List Branch) := [
  [.dual 80 [(⟨0, 0, 1, []⟩, 80), (⟨0, 8, 1, []⟩, 80), (⟨0, 19, 1, []⟩, 64), (⟨4, 0, 0, [16, 16, 24, 24, 24, 24]⟩, 20), (⟨4, 0, 0, [16, 16, 16, 16, 16, 16, 16, 16]⟩, 5), (⟨4, 0, 0, [11, 11, 11, 11, 11, 19]⟩, 16)], .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 8, 3, [24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨3, 19, 9, []⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩, .strict ⟨2, 0, 2, [24, 24, 24, 24, 24, 24]⟩, .strict ⟨1, 0, 0, [24, 24]⟩]
]

/-- The certificates of level 5, parents 11222 to 11920 pass the check. -/
theorem group27_9_l5c22 :
    Kernel.checkAll 27 9 5 72 1 72
      (Kernel.lps 27 9 5 false ((((Kernel.level 27 9 5 false 4).drop 11222).take 699).flatMap (Kernel.children 27 9 5 false)))
      certs27_9_l5c22 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
