module

public import Erdos361.Certificates.LowBandsDense.Doubling

/-! # Band-six shifted supports, order 31, target 1, piece 72 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 31 and target 1, piece 72. -/
def certs31_1_t72 : List (List Branch) := [
  [.dual 22 [(⟨0, 0, 1, []⟩, 22), (⟨0, 7, 1, []⟩, 22), (⟨4, 0, 0, [10, 10, 10, 10, 27, 27]⟩, 5), (⟨4, 0, 0, [3, 3, 3, 27, 27]⟩, 6), (⟨4, 0, 0, [3, 3, 3, 3, 10, 10]⟩, 1)], .strict ⟨2, 0, 2, [3, 10, 27, 27, 27]⟩],
  [.dual 42 [(⟨0, 0, 1, []⟩, 42), (⟨4, 0, 0, [10, 10, 10, 27, 27, 27]⟩, 14), (⟨4, 0, 0, [7, 7, 7, 7, 7, 7, 7]⟩, 6), (⟨4, 0, 0, [3, 3, 3, 3, 3, 3]⟩, 7)], .strict ⟨2, 0, 2, [3, 10, 27, 27, 27]⟩]
]

/-- The certificates of piece 72 pass the check: the supports grown from `[3, 7, 10, 27]`, `[3, 7, 10, 28]`, `[3, 7, 10, 30]`. -/
theorem piece31_1_t72 :
    Kernel.checkDoubles 31 1 9 112 1 56
      (Kernel.lps 31 1 4 false (Kernel.tsupports 31 1 4 false true 27 [[3, 7, 10, 27], [3, 7, 10, 28], [3, 7, 10, 30]]))
      certs31_1_t72 = true := by
  decide +kernel

end Erdos361.Certificates.LowBandsDense.Band6Shifted
