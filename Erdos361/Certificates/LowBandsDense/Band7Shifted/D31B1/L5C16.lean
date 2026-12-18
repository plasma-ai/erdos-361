module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 31, target 1, level 5, parents 5850 to 6350 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 31 and target 1, level 5, parents 5850 to 6350. -/
def certs31_1_l5c16 : List (List Branch) := [
  [.dual 34 [(⟨0, 0, 1, []⟩, 34), (⟨0, 11, 1, []⟩, 34), (⟨4, 0, 0, [20, 20, 29, 29, 29, 29]⟩, 17), (⟨4, 0, 0, [2, 22, 22, 22, 22, 22, 22, 22]⟩, 4), (⟨4, 0, 0, [2, 2, 2, 2, 2, 22]⟩, 6)], .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨3, 11, 4, [2, 2, 2, 22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [2, 11]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨2, 0, 2, [20, 20, 29, 29, 29, 29]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨2, 0, 2, [20, 20, 29, 29, 29, 29]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨2, 0, 2, [20, 20, 29, 29, 29, 29]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨2, 0, 2, [20, 20, 29, 29, 29, 29]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [29, 29]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [29, 29]⟩]
]

/-- The certificates of level 5, parents 5850 to 6350 pass the check. -/
theorem group31_1_l5c16 :
    Kernel.checkAll 31 1 5 72 1 72
      (Kernel.lps 31 1 5 false ((((Kernel.level 31 1 5 false 4).drop 5850).take 501).flatMap (Kernel.children 31 1 5 false)))
      certs31_1_l5c16 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
