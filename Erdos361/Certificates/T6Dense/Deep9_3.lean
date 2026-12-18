module

public import Erdos361.Certificates.T6Dense.Sparse

/-!
# The 4 inherited dense supports of order 9 and target 3

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- The word duals required for order 9 and target 3, by support level. -/
def deep9_3 : ℕ → List Cert
  | _ => []

/-- The last tested support level of order 9 and target 3 is exhaustive. -/
theorem deep9_3_empty : levelsFrom 9 3 [[]] 2 = [] := by decide +kernel

/-- The floors and the stored word duals bound every support of order 9 and target 3. -/
theorem deep9_3_ok : ∀ k,
    sparseOK 9 3 (NQ.ofFrac 21 23) (levelsFrom 9 3 [[]] k) (deep9_3 k) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | k + 2 => by
    rw [levelsFrom_empty deep9_3_empty (by omega : 2 ≤ k + 2)]
    rfl

end Erdos361.Certificates.T6Dense
