module

public import Erdos361.Certificates.Dual
public import Erdos361.Certificates.Kernel

/-! # Rank-word rows of the row-zero prime conductors -/

@[expose] public section

namespace Erdos361.Certificates.Row0PrimeConductors

/-- The rank-word rows on a nonnegative rank vector: every word whose ranks, counted from
one, sum to at least `p - 1` has total cost at least one. -/
def WordRows (p J : ℕ) (v : ℕ → ℝ) : Prop :=
  (∀ j < J, 0 ≤ v j) ∧
  ∀ rs : List ℕ, rs ≠ [] → (∀ j ∈ rs, j < J) →
    p - 1 ≤ (rs.map Nat.succ).sum → 1 ≤ (rs.map v).sum

end Erdos361.Certificates.Row0PrimeConductors
