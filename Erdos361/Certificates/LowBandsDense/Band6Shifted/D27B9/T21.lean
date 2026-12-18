module

public import Erdos361.Certificates.LowBandsDense.Tree

/-! # Band-six shifted supports, order 27, target 9, piece 21 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 27 and target 9, piece 21. -/
def certs27_9_t21 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨4, 0, 0, [5, 10, 25, 25, 25]⟩, 1)], .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨3, 5, 3, [25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨2, 0, 2, [5, 10, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨2, 0, 2, [5, 10, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [25, 25]⟩],
  [.dual 28 [(⟨0, 0, 1, []⟩, 28), (⟨0, 5, 1, []⟩, 28), (⟨4, 0, 0, [10, 10, 26, 26, 26, 26]⟩, 7), (⟨4, 0, 0, [10, 10, 10, 10, 10, 10, 10]⟩, 2)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .dual 180 [(⟨0, 0, 1, []⟩, 180), (⟨3, 5, 3, [26, 26, 26, 26, 26, 26]⟩, 19), (⟨3, 5, 3, [10, 10, 10, 10, 10, 26, 26]⟩, 33), (⟨3, 5, 8, [10, 10, 10, 10, 10]⟩, 3)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩],
  [.dual 14 [(⟨0, 0, 1, []⟩, 14), (⟨0, 5, 1, []⟩, 12), (⟨4, 0, 0, [10, 10, 10, 10, 26, 26]⟩, 3), (⟨4, 0, 0, [5, 10, 26, 26, 26, 26]⟩, 2)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .dual 180 [(⟨0, 0, 1, []⟩, 180), (⟨3, 5, 3, [26, 26, 26, 26, 26, 26]⟩, 19), (⟨3, 5, 3, [10, 10, 10, 10, 10, 26, 26]⟩, 33), (⟨3, 5, 8, [10, 10, 10, 10, 10]⟩, 3)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [10, 10]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨2, 0, 2, [10, 26]⟩, .strict ⟨1, 0, 0, [26, 26]⟩]
]

/-- The certificates of piece 21 pass the check: the supports grown from `[5, 10, 25]`, `[5, 10, 26]`. -/
theorem piece27_9_t21 :
    Kernel.checkAll 27 9 9 112 1 56
      (Kernel.lps 27 9 4 false (Kernel.tsupports 27 9 4 false true 24 [[5, 10, 25], [5, 10, 26]]))
      certs27_9_t21 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
