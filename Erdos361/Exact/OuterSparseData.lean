module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.UpperBound.Outer.Sparse

/-! # Quotients left by the sparse estimates on the outer bands -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The scalar and coupled estimates leave at most four labels.
Only the fourth label needs a further restriction on the order. -/
def OuterExceptional (S : AddSubmonoid ℕ) (n : ℕ) (s : ℝ) (k : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ∣ leastPositive S ∧ ¬ d ∣ n ∧
    let j := (rowResidues S d ⌊s * n⌋₊).card
    j ≤ 2 ∨ (k * (j - 1) + 2 ≤ d ∧ (j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k))

end Erdos361.Reciprocal
