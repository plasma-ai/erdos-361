module

public import Erdos361.Certificates.T6Dense.Sparse

/-!
# The 9 inherited dense supports of order 8 and target 4

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- The word duals required for order 8 and target 4, by support level. -/
def deep8_4 : ℕ → List Cert
  | _ => []

/-- The last tested support level of order 8 and target 4 is exhaustive. -/
theorem deep8_4_empty : levelsFrom 8 4 [[]] 3 = [] := by decide +kernel

/-- The floors and the stored word duals bound every support of order 8 and target 4. -/
theorem deep8_4_ok : ∀ k,
    sparseOK 8 4 (NQ.ofFrac 55 61) (levelsFrom 8 4 [[]] k) (deep8_4 k) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | k + 3 => by
    rw [levelsFrom_empty deep8_4_empty (by omega : 3 ≤ k + 3)]
    rfl

end Erdos361.Certificates.T6Dense
