module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 22 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 22. -/
def certs31_1_t22 : List (List Branch) := [
  [.dual 3 [(⟨0, 0, 1, []⟩, 3), (⟨0, 8, 1, []⟩, 3), (⟨0, 24, 1, []⟩, 3), (⟨4, 0, 0, [1, 1, 1, 9, 9, 9]⟩, 1)], .strict ⟨2, 0, 2, [8, 24]⟩],
  [.dual 25 [(⟨0, 0, 1, []⟩, 25), (⟨0, 8, 1, []⟩, 25), (⟨4, 0, 0, [9, 9, 24, 24, 24, 24, 24]⟩, 5), (⟨4, 0, 0, [9, 9, 9, 9, 9]⟩, 2), (⟨4, 0, 0, [1, 1, 1, 1, 1, 9]⟩, 5)], .strict ⟨2, 0, 2, [8, 24]⟩],
  [.dual 29 [(⟨0, 0, 1, []⟩, 29), (⟨0, 8, 1, []⟩, 29), (⟨0, 24, 1, []⟩, 29), (⟨4, 0, 0, [1, 9, 9, 9, 9, 9]⟩, 5), (⟨4, 0, 0, [1, 1, 1, 1, 1, 1, 9]⟩, 4)], .strict ⟨2, 0, 2, [8, 24]⟩],
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨0, 8, 1, []⟩, 8), (⟨4, 0, 0, [9, 9, 9, 9, 25]⟩, 1), (⟨4, 0, 0, [1, 1, 9, 25, 25]⟩, 4)], .strict ⟨2, 0, 2, [25, 25, 25, 25, 25]⟩],
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨0, 8, 1, []⟩, 8), (⟨4, 0, 0, [24, 24, 25, 25, 25]⟩, 3), (⟨4, 0, 0, [9, 9, 24, 25, 25]⟩, 2), (⟨4, 0, 0, [1, 1, 9, 25, 25]⟩, 4)], .strict ⟨2, 0, 2, [25, 25, 25, 25, 25]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 8, 1, []⟩, 6), (⟨0, 24, 1, []⟩, 6), (⟨4, 0, 0, [9, 9, 9, 25, 25]⟩, 2), (⟨4, 0, 0, [1, 1, 25, 25, 25]⟩, 3)], .strict ⟨2, 0, 2, [25, 25, 25, 25, 25]⟩]
]

/-- The certificates of piece 22 pass the check: the supports grown from 5 roots, `[1, 8, 9, 24]` to `[1, 8, 9, 30]`. -/
theorem piece31_1_t22 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 27 [[1, 8, 9, 24], [1, 8, 9, 25], [1, 8, 9, 26], [1, 8, 9, 29], [1, 8, 9, 30]]))
      certs31_1_t22 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
