module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-nine top supports, order 19, target 1 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band9Top

/-- The branch certificates of order 19 and target 1. -/
def certs19_1 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 10 [(⟨0, 0, 1, []⟩, 8), (⟨2, 0, 2, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩, .dual 13 [(⟨0, 0, 1, []⟩, 11), (⟨2, 0, 2, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 6, 1, []⟩, 1)], .strict ⟨1, 0, 0, [6, 6]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 6, 1, []⟩, 1)], .strict ⟨1, 0, 0, [6, 6]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .dual 11 [(⟨0, 0, 1, []⟩, 9), (⟨2, 0, 2, [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 9, 1, []⟩, 1)], .strict ⟨1, 0, 0, [9, 9]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 9, 1, []⟩, 1)], .strict ⟨1, 0, 0, [9, 9]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 14, 1, []⟩, 1)], .strict ⟨1, 0, 0, [14, 14]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 14, 1, []⟩, 1)], .strict ⟨1, 0, 0, [14, 14]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 15, 1, []⟩, 1)], .strict ⟨1, 0, 0, [15, 15]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 15, 1, []⟩, 1)], .strict ⟨1, 0, 0, [15, 15]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 18, 1, []⟩, 1)], .strict ⟨1, 0, 0, [18, 18]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 18, 1, []⟩, 1)], .strict ⟨1, 0, 0, [18, 18]⟩]
]

/-- The certificates of order 19 and target 1 pass the check. -/
theorem check19_1 : Kernel.check 19 1 9 true 3 55 1 110 certs19_1 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band9Top
