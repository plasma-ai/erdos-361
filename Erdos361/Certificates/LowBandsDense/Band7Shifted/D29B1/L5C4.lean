module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 1309 to 1712 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 1309 to 1712. -/
def certs29_1_l5c4 : List (List Branch) := [
  [.dual 9 [(⟨0, 0, 1, []⟩, 9), (⟨0, 15, 1, []⟩, 9), (⟨0, 22, 1, []⟩, 9), (⟨4, 0, 0, [8, 8, 8, 8, 23, 23, 23]⟩, 2), (⟨4, 0, 0, [1, 1, 1, 23, 23, 23]⟩, 1), (⟨4, 0, 0, [1, 1, 1, 1, 1, 1, 8]⟩, 1)], .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 15, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 15, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 15, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 15, 4, [23, 23, 23, 23, 23]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨3, 22, 4, []⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 22]⟩, .strict ⟨1, 0, 0, [23, 23]⟩]
]

/-- The certificates of level 5, parents 1309 to 1712 pass the check. -/
theorem group29_1_l5c4 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 1309).take 404).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c4 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
