module

public import Erdos361.Certificates.LowBandsDense.Checker

/-! # Band-seven top supports, order 18, target 6 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band7Top

/-- The branch certificates of order 18 and target 6. -/
def certs18_6 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 17, 1, []⟩, 1)], .strict ⟨1, 0, 0, [17, 17]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]⟩, 1)], .strict ⟨1, 0, 0, [17, 17]⟩]
]

/-- The certificates of order 18 and target 6 pass the check. -/
theorem check18_6 : Kernel.check 18 6 7 true 5 72 1 72 certs18_6 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band7Top
