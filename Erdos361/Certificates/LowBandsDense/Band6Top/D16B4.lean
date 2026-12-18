module

public import Erdos361.Certificates.LowBandsDense.TreeSound

/-! # Band-six top supports, order 16, target 4, one piece (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The branch certificates of order 16 and target 4, piece 0. -/
def certs16_4_t0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 3, 1, []⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]⟩, 1)], .strict ⟨1, 0, 0, [3, 3]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 15, 1, []⟩, 1)], .strict ⟨1, 0, 0, [15, 15]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]⟩, 1)], .strict ⟨1, 0, 0, [15, 15]⟩]
]

/-- The certificates of piece 0 pass the check: the supports grown from `[]`. -/
theorem piece16_4_t0 :
    Kernel.checkAll 16 4 9 112 1 56
      (Kernel.lps 16 4 6 true (Kernel.tsupports 16 4 6 true false 16 [[]]))
      certs16_4_t0 = true := by
  decide +kernel

/-- Order 16 and target 4 pass the check with some certificates. -/
theorem check16_4 :
    ∃ certs, Kernel.check 16 4 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    (Kernel.passes_of_checkAll piece16_4_t0)

end Erdos361.Certificates.LowBandsDense.Band6Top
