module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 19076 to 19583 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 19076 to 19583. -/
def certs31_1_l5c45 : List (List Branch) := [
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 8, 1, []⟩, 6), (⟨4, 0, 0, [16, 16, 16, 16, 16, 16]⟩, 1), (⟨4, 0, 0, [15, 23, 30, 30, 30, 30]⟩, 6)], .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [16, 16, 16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 15, 3, [16, 16, 16, 16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [16, 16, 16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 8, 3, [16, 23]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [16, 16, 16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 15, 3, [16, 16, 16, 16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 23, 4, [16, 16, 16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [16, 16]⟩, .strict ⟨1, 0, 0, [30, 30]⟩]
]

/-- The certificates of level 5, parents 19076 to 19583 pass the check. -/
theorem group31_1_l5c45 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 19076).take 508).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c45 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
