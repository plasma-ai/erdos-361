module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-eight shifted supports, order 27, target 9, level 3, parents 282 to 324 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Shifted

/-- The branch certificates of order 27 and target 9, level 3, parents 282 to 324. -/
def certs27_9_l3c1 : List (List Branch) := [
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨0, 23, 1, []⟩, 8), (⟨4, 0, 0, [19, 21, 21, 21, 21, 21, 21, 21, 21]⟩, 1), (⟨4, 0, 0, [19, 19, 19, 19, 19, 19, 19]⟩, 1)], .strict ⟨3, 23, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [21, 23]⟩, .strict ⟨1, 0, 0, [19, 19]⟩, .strict ⟨3, 23, 3, [21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [21, 23]⟩, .strict ⟨2, 0, 2, [21, 23, 23, 23]⟩, .strict ⟨2, 0, 2, [21, 23, 23, 23]⟩, .strict ⟨2, 0, 2, [21, 23, 23, 23]⟩, .strict ⟨1, 0, 0, [21, 23]⟩, .strict ⟨2, 0, 2, [21, 23, 23, 23]⟩, .strict ⟨2, 0, 2, [21, 23, 23, 23]⟩, .strict ⟨2, 0, 2, [21, 23, 23, 23]⟩, .strict ⟨1, 0, 0, [21, 23]⟩]
]

/-- The certificates of level 3, parents 282 to 324 pass the check. -/
theorem group27_9_l3c1 :
    Kernel.checkAll 27 9 11 180 1 90
      (Kernel.lps 27 9 6 false ((((Kernel.level 27 9 6 false 2).drop 282).take 43).flatMap (Kernel.children 27 9 6 false)))
      certs27_9_l3c1 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Shifted
