module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-eight top supports, order 17, target 1 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band8Top

/-- The branch certificates of order 17 and target 1. -/
def certs17_1 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [2, 2, 2, 2, 2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 13 [(⟨0, 0, 1, []⟩, 11), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 10, 1, []⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 12, 1, []⟩, 1)], .strict ⟨1, 0, 0, [12, 12]⟩, .dual 10 [(⟨0, 0, 1, []⟩, 8), (⟨2, 0, 2, [12, 12, 12, 12, 12, 12, 12, 12, 12, 12]⟩, 1)], .strict ⟨1, 0, 0, [12, 12]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 14, 1, []⟩, 1)], .strict ⟨1, 0, 0, [14, 14]⟩, .dual 11 [(⟨0, 0, 1, []⟩, 9), (⟨2, 0, 2, [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14]⟩, 1)], .strict ⟨1, 0, 0, [14, 14]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 16, 1, []⟩, 1)], .strict ⟨1, 0, 0, [16, 16]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 16, 1, []⟩, 1)], .strict ⟨1, 0, 0, [16, 16]⟩]
]

/-- The certificates of order 17 and target 1 pass the check. -/
theorem check17_1 : Kernel.check 17 1 8 true 11 180 1 90 certs17_1 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band8Top
