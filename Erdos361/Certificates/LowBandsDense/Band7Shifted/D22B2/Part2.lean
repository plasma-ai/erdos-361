module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-seven shifted supports, order 22, target 2, LPs 233 to 234 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Shifted

/-- The branch certificates of order 22 and target 2, LPs 233 to 234. -/
def certs22_2_p2 : List (List Branch) := [
  [.dual 2 [(⟨0, 0, 1, []⟩, 2), (⟨0, 11, 1, []⟩, 2), (⟨4, 0, 0, [7, 7, 7, 7, 20, 20]⟩, 1), (⟨4, 0, 0, [7, 7, 7, 7, 9, 9]⟩, 1)], .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨3, 11, 3, [7, 7, 7, 7, 7]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [7, 11]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨2, 0, 2, [7, 7, 7, 7, 20, 20]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨2, 0, 2, [7, 7, 7, 7, 20, 20]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [7, 11]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩, .strict ⟨1, 0, 0, [9, 9]⟩, .strict ⟨1, 0, 0, [20, 20]⟩],
  [.dual 48 [(⟨0, 0, 1, []⟩, 48), (⟨0, 7, 1, []⟩, 48), (⟨4, 0, 0, [15, 15, 15, 15, 15, 15]⟩, 8), (⟨4, 0, 0, [14, 14, 21, 21, 21, 21]⟩, 12), (⟨4, 0, 0, [14, 14, 14, 14, 14, 14, 14, 14]⟩, 3)], .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨3, 7, 3, [14, 14, 21, 21, 21]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [14, 14]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨2, 0, 2, [15, 15, 15, 15, 15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩, .strict ⟨1, 0, 0, [15, 15]⟩, .strict ⟨1, 0, 0, [21, 21]⟩]
]

/-- The certificates of LPs 233 to 234 pass the check. -/
theorem slice22_2_p2 : Kernel.checkAll 22 2 5 72 1 72
    (((Kernel.problems 22 2 5 false).drop 233).take 2) certs22_2_p2 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Shifted
