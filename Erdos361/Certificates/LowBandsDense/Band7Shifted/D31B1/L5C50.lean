module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 21882 to 22576 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 21882 to 22576. -/
def certs31_1_l5c50 : List (List Branch) := [
  [.dual 42 [(⟨0, 0, 1, []⟩, 42), (⟨0, 10, 1, []⟩, 42), (⟨4, 0, 0, [21, 21, 21, 21, 21, 21, 21]⟩, 6), (⟨4, 0, 0, [19, 19, 19, 30, 30, 30]⟩, 14), (⟨4, 0, 0, [19, 19, 19, 19, 20, 20]⟩, 21)], .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨3, 10, 3, [19, 19, 19, 19, 19]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨2, 0, 2, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [30, 30]⟩]
]

/-- The certificates of level 5, parents 21882 to 22576 pass the check. -/
theorem group31_1_l5c50 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 21882).take 695).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c50 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
