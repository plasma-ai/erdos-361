module

public import Erdos361.Certificates.LowBandsDense.TreeSound

/-! # Band-six top supports, order 9, target 3, one piece (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The branch certificates of order 9 and target 3, piece 0. -/
def certs9_3_t0 : List (List Branch) := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
]

/-- The certificates of piece 0 pass the check: the supports grown from `[]`. -/
theorem piece9_3_t0 :
    Kernel.checkAll 9 3 9 112 1 56
      (Kernel.lps 9 3 6 true (Kernel.tsupports 9 3 6 true false 9 [[]]))
      certs9_3_t0 = true := by
  decide +kernel

/-- Order 9 and target 3 pass the check with some certificates. -/
theorem check9_3 :
    ∃ certs, Kernel.check 9 3 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    (Kernel.passes_of_checkAll piece9_3_t0)

end Erdos361.Certificates.LowBandsDense.Band6Top
