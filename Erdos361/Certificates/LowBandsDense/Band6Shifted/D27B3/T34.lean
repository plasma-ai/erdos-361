module

public import Erdos361.Certificates.LowBandsDense.Tree

/-! # Band-six shifted supports, order 27, target 3, piece 34 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 27 and target 3, piece 34. -/
def certs27_3_t34 : List (List Branch) := [
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 11, 1, []⟩, 3), (⟨4, 0, 0, [11, 25, 25, 25, 25]⟩, 1)], .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨2, 0, 2, [11, 25, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨2, 0, 2, [11, 25, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨0, 25, 1, []⟩, 4), (⟨4, 0, 0, [11, 11, 11, 11, 11, 11, 25, 25]⟩, 1)], .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨2, 0, 2, [11, 25, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨2, 0, 2, [11, 25, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [25, 25]⟩],
  [.dual 3 [(⟨0, 0, 1, []⟩, 3), (⟨4, 0, 0, [11, 11, 11, 26, 26, 26]⟩, 1)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [26, 26]⟩, .dual 2 [(⟨2, 0, 2, [11, 11, 11, 26, 26, 26]⟩, 1)], .strict ⟨1, 0, 0, [26, 26]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [26, 26]⟩],
  [.dual 11 [(⟨0, 0, 1, []⟩, 11), (⟨0, 26, 1, []⟩, 8), (⟨4, 0, 0, [11, 25, 25, 25, 25]⟩, 2), (⟨4, 0, 0, [11, 11, 11, 25, 26]⟩, 3)], .strict ⟨3, 26, 8, [11]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨1, 0, 0, [11, 11]⟩, .strict ⟨1, 0, 0, [11, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [11, 25, 25, 25, 25]⟩, .strict ⟨2, 0, 2, [11, 26, 26, 26, 26, 26, 26, 26, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩, .strict ⟨2, 0, 2, [11, 25, 25, 25, 25]⟩, .strict ⟨1, 0, 0, [11, 26]⟩, .strict ⟨1, 0, 0, [25, 25]⟩, .strict ⟨1, 0, 0, [25, 26]⟩]
]

/-- The certificates of piece 34 pass the check: the supports grown from `[11, 25]`, `[11, 26]`. -/
theorem piece27_3_t34 :
    Kernel.checkAll 27 3 9 112 1 56
      (Kernel.lps 27 3 4 false (Kernel.tsupports 27 3 4 false true 25 [[11, 25], [11, 26]]))
      certs27_3_t34 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
