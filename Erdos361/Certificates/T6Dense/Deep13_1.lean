module

public import Erdos361.Certificates.T6Dense.Sparse

/-!
# The 49 inherited dense supports of order 13 and target 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- The word duals required for order 13 and target 1, by support level. -/
def deep13_1 : ℕ → List Cert
  | 2 => [
    ⟨[4, 12], 3, [([4, 12, 12, 12], 1)]⟩,
    ⟨[6, 12], 5, [([6, 12, 12, 12, 12, 12], 1)]⟩]
  | 3 => [
    ⟨[2, 3, 4], 2, [([3, 3, 4, 4], 1)]⟩,
    ⟨[2, 3, 5], 3, [([3, 3, 3, 5], 1)]⟩,
    ⟨[2, 4, 11], 3, [([2, 4, 4, 4], 1)]⟩,
    ⟨[2, 5, 8], 2, [([2, 2, 5, 5], 1)]⟩,
    ⟨[3, 5, 10], 3, [([3, 3, 3, 5], 1)]⟩,
    ⟨[3, 6, 10], 4, [([3, 6, 6, 6, 6], 1)]⟩,
    ⟨[4, 8, 12], 3, [([4, 12, 12, 12], 1)]⟩,
    ⟨[5, 6, 10], 3, [([5, 5, 5, 6, 6], 1)]⟩,
    ⟨[5, 6, 12], 15, [([5, 5, 5, 12], 5), ([6, 12, 12, 12, 12, 12], 2)]⟩,
    ⟨[5, 8, 12], 3, [([5, 5, 5, 12], 1)]⟩,
    ⟨[6, 10, 12], 2, [([6, 10, 12, 12], 1)]⟩,
    ⟨[6, 11, 12], 2, [([6, 11, 11, 12], 1)]⟩]
  | _ => []

/-- The last tested support level of order 13 and target 1 is exhaustive. -/
theorem deep13_1_empty : levelsFrom 13 1 [[]] 4 = [] := by decide +kernel

/-- The floors and the stored word duals bound every support of order 13 and target 1. -/
theorem deep13_1_ok : ∀ k,
    sparseOK 13 1 (NQ.ofFrac 71 75) (levelsFrom 13 1 [[]] k) (deep13_1 k) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | k + 4 => by
    rw [levelsFrom_empty deep13_1_empty (by omega : 4 ≤ k + 4)]
    rfl

end Erdos361.Certificates.T6Dense
