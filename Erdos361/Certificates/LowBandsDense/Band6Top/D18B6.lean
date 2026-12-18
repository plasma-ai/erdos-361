module

public import Erdos361.Certificates.LowBandsDense.TreeSound

/-! # Band-six top supports, order 18, target 6, one piece (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The branch certificates of order 18 and target 6, piece 0. -/
def certs18_6_t0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11]⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 17, 1, []⟩, 1)], .strict ⟨1, 0, 0, [17, 17]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 10), (⟨2, 0, 2, [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17]⟩, 1)], .strict ⟨1, 0, 0, [17, 17]⟩]
]

/-- The certificates of piece 0 pass the check: the supports grown from `[]`. -/
theorem piece18_6_t0 :
    Kernel.checkAll 18 6 9 112 1 56
      (Kernel.lps 18 6 6 true (Kernel.tsupports 18 6 6 true false 18 [[]]))
      certs18_6_t0 = true := by
  decide +kernel

/-- Order 18 and target 6 pass the check with some certificates. -/
theorem check18_6 :
    ∃ certs, Kernel.check 18 6 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    (Kernel.passes_of_checkAll piece18_6_t0)

end Erdos361.Certificates.LowBandsDense.Band6Top
