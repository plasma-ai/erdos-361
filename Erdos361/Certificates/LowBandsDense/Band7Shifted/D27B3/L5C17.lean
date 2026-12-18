module

public import Erdos361.Certificates.LowBandsDense.Levels

/-! # Band-seven shifted supports, order 27, target 3, level 5, parents 8155 to 8745 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 27 and target 3, level 5, parents 8155 to 8745. -/
def certs27_3_l5c17 : List (List Branch) := [
  [.dual 80 [(⟨0, 0, 1, []⟩, 80), (⟨0, 11, 1, []⟩, 64), (⟨0, 16, 1, []⟩, 80), (⟨4, 0, 0, [11, 22, 22, 22, 22, 22]⟩, 16), (⟨4, 0, 0, [5, 5, 21, 21, 21, 21]⟩, 20), (⟨4, 0, 0, [5, 5, 5, 5, 5, 5, 5, 5]⟩, 5)], .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨3, 16, 3, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨3, 11, 3, [21, 21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨3, 16, 3, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨3, 16, 3, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨3, 11, 3, [21, 21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨3, 16, 3, [21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨2, 0, 2, [21, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [22, 22]⟩]
]

/-- The certificates of level 5, parents 8155 to 8745 pass the check. -/
theorem group27_3_l5c17 :
    Kernel.checkAll 27 3 5 72 1 72
      (Kernel.lps 27 3 5 false ((((Kernel.level 27 3 5 false 4).drop 8155).take 591).flatMap (Kernel.children 27 3 5 false)))
      certs27_3_l5c17 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
