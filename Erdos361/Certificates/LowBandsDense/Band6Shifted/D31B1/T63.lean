module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 63 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 63. -/
def certs31_1_t63 : List (List Branch) := [
  [.dual 9 [(⟨0, 0, 1, []⟩, 9), (⟨0, 3, 1, []⟩, 9), (⟨4, 0, 0, [9, 9, 9, 9, 9]⟩, 1), (⟨4, 0, 0, [6, 9, 10, 10, 10]⟩, 3), (⟨4, 0, 0, [6, 6, 6, 6, 6, 6, 9]⟩, 1)], .strict ⟨3, 3, 4, [10, 10]⟩, .strict ⟨2, 0, 2, [6, 6, 10, 10]⟩, .strict ⟨2, 0, 2, [6, 6, 10, 10]⟩],
  [.dual 2 [(⟨0, 0, 1, []⟩, 2), (⟨0, 3, 1, []⟩, 1), (⟨4, 0, 0, [6, 6, 9, 9, 11]⟩, 1), (⟨4, 0, 0, [3, 9, 9, 9, 11]⟩, 1)], .strict ⟨3, 3, 3, [6, 6, 11]⟩, .strict ⟨2, 0, 2, [6, 6, 9, 11]⟩, .strict ⟨2, 0, 2, [6, 6, 9, 11]⟩],
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨0, 3, 1, []⟩, 8), (⟨4, 0, 0, [28, 28, 28, 28, 28, 28, 28]⟩, 1), (⟨4, 0, 0, [11, 11, 11, 11, 28]⟩, 1), (⟨4, 0, 0, [6, 6, 9, 9, 11]⟩, 4)], .strict ⟨3, 3, 3, [6, 9, 11, 28]⟩, .strict ⟨2, 0, 2, [6, 9, 9, 11, 28]⟩, .strict ⟨2, 0, 2, [6, 9, 9, 11, 28]⟩]
]

/-- The certificates of piece 63 pass the check: the supports grown from `[3, 6, 9, 10]`, `[3, 6, 9, 11]`. -/
theorem piece31_1_t63 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 27 [[3, 6, 9, 10], [3, 6, 9, 11]]))
      certs31_1_t63 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
