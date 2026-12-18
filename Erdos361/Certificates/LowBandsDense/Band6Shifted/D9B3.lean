module

public import Erdos361.Certificates.LowBandsDense.TreeSound

/-! # Band-six shifted supports, order 9, target 3, one piece (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The branch certificates of order 9 and target 3, piece 0. -/
def certs9_3_t0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨4, 0, 0, [2, 2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 2 [(⟨2, 0, 2, [2, 2, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨4, 0, 0, [5, 5, 5, 5, 5, 5]⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 2 [(⟨2, 0, 2, [5, 5, 5, 5, 5, 5]⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩],
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨4, 0, 0, [8, 8, 8, 8, 8, 8]⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 2 [(⟨2, 0, 2, [8, 8, 8, 8, 8, 8]⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩]
]

/-- The certificates of piece 0 pass the check: the supports grown from `[]`. -/
theorem piece9_3_t0 :
    Kernel.checkAll 9 3 9 112 1 56
      (Kernel.lps 9 3 4 false (Kernel.tsupports 9 3 4 false true 9 [[]]))
      certs9_3_t0 = true := by
  decide +kernel

/-- Order 9 and target 3 pass the check with some certificates. -/
theorem check9_3 :
    ∃ certs, Kernel.check 9 3 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    (Kernel.passes_of_checkAll piece9_3_t0)

end Erdos361.Certificates.LowBandsDense.Band6Shifted
