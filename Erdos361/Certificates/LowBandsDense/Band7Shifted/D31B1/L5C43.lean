module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 18010 to 18643 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 18010 to 18643. -/
def certs31_1_l5c43 : List (List Branch) := [
  [.dual 9 [(⟨0, 0, 1, []⟩, 9), (⟨0, 15, 1, []⟩, 9), (⟨0, 23, 1, []⟩, 9), (⟨4, 0, 0, [22, 22, 22, 30, 30, 30]⟩, 3), (⟨4, 0, 0, [7, 7, 7, 7, 7, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [22, 22, 22, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 15, 3, [22, 30, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [22, 22, 22, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [22, 22, 22, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 15, 3, [22, 30, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [22, 22, 22, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [22, 22, 22, 30, 30, 30]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [22, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩]
]

/-- The certificates of level 5, parents 18010 to 18643 pass the check. -/
theorem group31_1_l5c43 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 18010).take 634).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c43 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
