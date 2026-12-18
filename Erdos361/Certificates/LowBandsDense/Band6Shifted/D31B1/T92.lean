module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 92 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 92. -/
def certs31_1_t92 : List (List Branch) := [
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 7, 1, []⟩, 6), (⟨4, 0, 0, [11, 28, 28, 28, 28, 28, 28]⟩, 1), (⟨4, 0, 0, [11, 11, 11, 11, 11]⟩, 1), (⟨4, 0, 0, [4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨2, 0, 2, [7, 28, 28]⟩],
  [.dual 84 [(⟨0, 0, 1, []⟩, 84), (⟨0, 7, 1, []⟩, 84), (⟨4, 0, 0, [28, 28, 28, 28, 28, 28, 28]⟩, 10), (⟨4, 0, 0, [4, 4, 11, 11, 11]⟩, 28), (⟨4, 0, 0, [4, 4, 4, 4, 28, 28]⟩, 7)], .strict ⟨2, 0, 2, [7, 28, 28]⟩]
]

/-- The certificates of piece 92 pass the check: the supports grown from `[4, 7, 11, 28]`. -/
theorem piece31_1_t92 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 27 [[4, 7, 11, 28]]))
      certs31_1_t92 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
