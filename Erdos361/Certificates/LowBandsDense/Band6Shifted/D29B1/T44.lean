module

public import Erdos361.Certificates.LowBandsDense.Tree

/-! # Band-six shifted supports, order 29, target 1, piece 44 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 29 and target 1, piece 44. -/
def certs29_1_t44 : List (List Branch) := [
  [.dual 2 [(⟨0, 0, 1, []⟩, 2), (⟨0, 4, 1, []⟩, 2), (⟨4, 0, 0, [8, 8, 8, 28, 28]⟩, 1)], .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨3, 4, 4, [8, 8, 28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [4, 28, 28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨2, 0, 2, [4, 28, 28, 28]⟩, .strict ⟨1, 0, 0, [28, 28]⟩, .strict ⟨1, 0, 0, [8, 8]⟩, .strict ⟨1, 0, 0, [28, 28]⟩]
]

/-- The certificates of piece 44 pass the check: the supports grown from `[4, 8, 28]`. -/
theorem piece29_1_t44 :
    Kernel.checkAll 29 1 9 112 1 56
      (Kernel.lps 29 1 4 false (Kernel.tsupports 29 1 4 false true 26 [[4, 8, 28]]))
      certs29_1_t44 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
