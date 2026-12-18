module

public import Erdos361.Certificates.T6Dense.Sparse

/-!
# The 193 inherited dense supports of order 16 and target 8

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- The word duals required for order 16 and target 8, by support level. -/
def deep16_8 : ℕ → List Cert
  | 4 => [
    ⟨[1, 2, 13, 15], 3, [([1, 13, 13, 13], 1)]⟩,
    ⟨[1, 3, 9, 10], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 3, 9, 11], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 3, 9, 13], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 3, 11, 14], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 3, 11, 15], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 3, 13, 15], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 3, 14, 15], 2, [([1, 1, 3, 3], 1)]⟩,
    ⟨[1, 5, 9, 11], 3, [([1, 1, 1, 5], 1)]⟩,
    ⟨[1, 5, 9, 13], 3, [([1, 1, 1, 5], 1)]⟩,
    ⟨[1, 5, 10, 11], 3, [([1, 1, 1, 5], 1)]⟩,
    ⟨[1, 5, 11, 15], 3, [([1, 1, 1, 5], 1)]⟩,
    ⟨[1, 5, 13, 15], 3, [([1, 1, 1, 5], 1)]⟩,
    ⟨[1, 9, 10, 11], 2, [([1, 1, 11, 11], 1)]⟩,
    ⟨[2, 5, 7, 9], 3, [([5, 5, 5, 9], 1)]⟩,
    ⟨[2, 5, 7, 13], 2, [([5, 5, 7, 7], 1)]⟩,
    ⟨[2, 5, 13, 15], 2, [([5, 5, 15, 15], 1)]⟩,
    ⟨[3, 6, 7, 13], 3, [([3, 7, 7, 7], 1)]⟩,
    ⟨[3, 7, 9, 11], 2, [([3, 3, 7, 11], 1)]⟩,
    ⟨[3, 7, 9, 13], 2, [([3, 3, 9, 9], 1)]⟩,
    ⟨[3, 7, 11, 15], 3, [([3, 3, 3, 15], 1)]⟩,
    ⟨[3, 7, 13, 15], 3, [([3, 3, 3, 15], 1)]⟩,
    ⟨[3, 9, 10, 13], 2, [([3, 3, 9, 9], 1)]⟩,
    ⟨[3, 9, 11, 14], 2, [([3, 3, 9, 9], 1)]⟩,
    ⟨[5, 6, 7, 15], 2, [([5, 5, 7, 7], 1)]⟩,
    ⟨[5, 6, 11, 15], 2, [([5, 5, 15, 15], 1)]⟩,
    ⟨[5, 7, 9, 11], 3, [([5, 5, 5, 9], 1)]⟩,
    ⟨[5, 7, 9, 13], 3, [([5, 5, 5, 9], 1)]⟩,
    ⟨[5, 7, 11, 15], 2, [([5, 5, 7, 7], 1)]⟩,
    ⟨[5, 7, 13, 15], 2, [([5, 5, 7, 7], 1)]⟩,
    ⟨[6, 7, 13, 15], 2, [([7, 7, 13, 13], 1)]⟩,
    ⟨[7, 9, 11, 14], 3, [([7, 11, 11, 11], 1)]⟩]
  | _ => []

/-- The last tested support level of order 16 and target 8 is exhaustive. -/
theorem deep16_8_empty : levelsFrom 16 8 [[]] 5 = [] := by decide +kernel

/-- The floors and the stored word duals bound every support of order 16 and target 8. -/
theorem deep16_8_ok : ∀ k,
    sparseOK 16 8 (NQ.ofFrac 59 61) (levelsFrom 16 8 [[]] k) (deep16_8 k) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | k + 5 => by
    rw [levelsFrom_empty deep16_8_empty (by omega : 5 ≤ k + 5)]
    rfl

end Erdos361.Certificates.T6Dense
