module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 29, target 1, level 5, parents 12055 to 12526 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 29 and target 1, level 5, parents 12055 to 12526. -/
def certs29_1_l5c27 : List (List Branch) := [
  [.dual 90 [(⟨0, 0, 1, []⟩, 90), (⟨0, 6, 1, []⟩, 72), (⟨0, 23, 1, []⟩, 90), (⟨4, 0, 0, [17, 17, 17, 17, 17, 17, 17, 17, 17]⟩, 10), (⟨4, 0, 0, [11, 11, 11, 11, 11, 11]⟩, 15), (⟨4, 0, 0, [6, 12, 12, 12, 12, 12]⟩, 18)], .strict ⟨3, 23, 3, [12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨3, 23, 3, [12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨3, 6, 3, [12]⟩, .strict ⟨3, 23, 3, [12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨3, 23, 3, [12, 12, 12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨2, 0, 2, [12, 12, 12, 23]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [12, 12]⟩, .strict ⟨1, 0, 0, [17, 17]⟩, .strict ⟨1, 0, 0, [17, 17]⟩]
]

/-- The certificates of level 5, parents 12055 to 12526 pass the check. -/
theorem group29_1_l5c27 :
    Kernel.checkAll 29 1 5 72 1 72
      (Kernel.lps 29 1 5 false ((((Kernel.level 29 1 5 false 4).drop 12055).take 472).flatMap (Kernel.children 29 1 5 false)))
      certs29_1_l5c27 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
