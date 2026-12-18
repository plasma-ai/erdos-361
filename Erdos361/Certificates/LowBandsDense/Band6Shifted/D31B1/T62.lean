module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 62 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 62. -/
def certs31_1_t62 : List (List Branch) := [
  [.dual 2 [(⟨0, 0, 1, []⟩, 2), (⟨0, 3, 1, []⟩, 2), (⟨4, 0, 0, [6, 6, 6, 7, 7]⟩, 1)], .strict ⟨3, 3, 4, [6, 7, 7]⟩, .strict ⟨2, 0, 2, [6, 6, 6, 7, 7]⟩, .strict ⟨2, 0, 2, [6, 6, 6, 7, 7]⟩],
  [.dual 2 [(⟨0, 0, 1, []⟩, 2), (⟨0, 3, 1, []⟩, 1), (⟨4, 0, 0, [6, 6, 6, 7, 7]⟩, 1), (⟨4, 0, 0, [3, 6, 6, 24, 24]⟩, 1)], .strict ⟨3, 3, 3, [6, 24, 24]⟩, .strict ⟨2, 0, 2, [6, 6, 6, 7, 7]⟩, .strict ⟨2, 0, 2, [6, 6, 6, 7, 7]⟩],
  [.dual 15 [(⟨0, 0, 1, []⟩, 15), (⟨4, 0, 0, [8, 8, 8, 14, 14, 14]⟩, 1), (⟨4, 0, 0, [3, 8, 8, 8, 8]⟩, 3), (⟨4, 0, 0, [3, 6, 6, 6, 14]⟩, 12)], .strict ⟨3, 3, 4, [6, 14]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩],
  [.dual 57 [(⟨0, 0, 1, []⟩, 57), (⟨0, 3, 1, []⟩, 57), (⟨4, 0, 0, [8, 8, 28, 28, 28]⟩, 19), (⟨4, 0, 0, [6, 8, 8, 8, 8]⟩, 2), (⟨4, 0, 0, [6, 6, 6, 6, 6, 8]⟩, 11)], .strict ⟨3, 3, 4, [6, 6, 8]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 3, 1, []⟩, 6), (⟨4, 0, 0, [8, 8, 28, 28, 28]⟩, 2), (⟨4, 0, 0, [6, 6, 8, 9, 9]⟩, 3)], .strict ⟨3, 3, 3, [8, 9, 9, 28]⟩, .strict ⟨2, 0, 2, [8, 9, 9, 9, 28]⟩, .strict ⟨2, 0, 2, [8, 9, 9, 9, 28]⟩],
  [.dual 5 [(⟨0, 0, 1, []⟩, 5), (⟨0, 3, 1, []⟩, 1), (⟨4, 0, 0, [8, 8, 28, 28, 28, 28]⟩, 1), (⟨4, 0, 0, [8, 8, 8, 14, 28]⟩, 1), (⟨4, 0, 0, [3, 6, 6, 6, 14]⟩, 4)], .strict ⟨3, 14, 3, [8, 8, 8, 28]⟩, .strict ⟨3, 3, 3, [6, 6, 14, 28]⟩, .strict ⟨3, 14, 3, [8, 8, 8, 28]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩, .strict ⟨3, 14, 3, [8, 8, 8, 28]⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩, .strict ⟨3, 14, 3, [8, 8, 8, 28]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨0, 3, 1, []⟩, 1), (⟨4, 0, 0, [8, 8, 28, 28, 28]⟩, 2), (⟨4, 0, 0, [8, 8, 8, 17, 28]⟩, 1), (⟨4, 0, 0, [3, 6, 6, 6, 17]⟩, 6)], .strict ⟨3, 17, 11, []⟩, .strict ⟨3, 3, 3, [6, 17]⟩, .strict ⟨3, 17, 11, []⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩, .strict ⟨3, 17, 11, []⟩, .strict ⟨2, 0, 2, [8, 8, 8, 8]⟩, .strict ⟨3, 17, 11, []⟩]
]

/-- The certificates of piece 62 pass the check: the supports grown from `[3, 6, 7]`, `[3, 6, 8]`. -/
theorem piece31_1_t62 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 28 [[3, 6, 7], [3, 6, 8]]))
      certs31_1_t62 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
