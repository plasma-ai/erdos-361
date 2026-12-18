module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-nine top supports, order 27, target 9 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band9Top

/-- The branch certificates of order 27 and target 9. -/
def certs27_9 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 14, 1, []⟩, 1)], .strict ⟨1, 0, 0, [14, 14]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 14, 1, []⟩, 1)], .strict ⟨1, 0, 0, [14, 14]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 17, 1, []⟩, 1)], .strict ⟨1, 0, 0, [17, 17]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 17, 1, []⟩, 1)], .strict ⟨1, 0, 0, [17, 17]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 20, 1, []⟩, 1)], .strict ⟨1, 0, 0, [20, 20]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 20, 1, []⟩, 1)], .strict ⟨1, 0, 0, [20, 20]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 23, 1, []⟩, 1)], .strict ⟨1, 0, 0, [23, 23]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 23, 1, []⟩, 1)], .strict ⟨1, 0, 0, [23, 23]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 26, 1, []⟩, 1)], .strict ⟨1, 0, 0, [26, 26]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 26, 1, []⟩, 1)], .strict ⟨1, 0, 0, [26, 26]⟩]
]

/-- The certificates of order 27 and target 9 pass the check. -/
theorem check27_9 : Kernel.check 27 9 9 true 3 55 1 110 certs27_9 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band9Top
