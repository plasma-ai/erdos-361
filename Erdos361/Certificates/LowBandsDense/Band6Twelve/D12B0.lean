module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-six shifted supports at the target zero, order 12, target 0 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Twelve

/-- The branch certificates of order 12 and target 0. -/
def certs12_0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 1, 1, []⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 1, 1, []⟩, 5), (⟨4, 0, 0, [2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨3, 1, 4, [2, 2, 2, 2]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 6, 1, []⟩, 3), (⟨4, 0, 0, [1, 1, 1, 1, 6]⟩, 1)], .strict ⟨3, 6, 4, []⟩, .strict ⟨1, 0, 0, [1, 1]⟩, .strict ⟨3, 6, 4, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 7, 1, []⟩, 5), (⟨4, 0, 0, [2, 2, 2, 2, 2]⟩, 1)], .strict ⟨3, 7, 12, []⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨3, 7, 12, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 6, 1, []⟩, 3), (⟨4, 0, 0, [5, 5, 5, 5, 6]⟩, 1)], .strict ⟨3, 6, 4, []⟩, .strict ⟨1, 0, 0, [5, 5]⟩, .strict ⟨3, 6, 4, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 5, 1, []⟩, 5), (⟨4, 0, 0, [10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨3, 5, 4, [10, 10, 10, 10]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 6, 1, []⟩, 3), (⟨4, 0, 0, [6, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨3, 6, 4, []⟩, .strict ⟨1, 0, 0, [7, 7]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 6, 1, []⟩, 3), (⟨4, 0, 0, [6, 11, 11, 11, 11]⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨3, 6, 4, []⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 11, 1, []⟩, 5), (⟨4, 0, 0, [10, 10, 10, 10, 10]⟩, 1)], .strict ⟨3, 11, 12, []⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨3, 11, 12, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩, .strict ⟨2, 0, 2, []⟩]
]

/-- The certificates of order 12 and target 0 pass the check. -/
theorem check12_0 : Kernel.check 12 0 4 false 9 112 13 840 certs12_0 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Twelve
