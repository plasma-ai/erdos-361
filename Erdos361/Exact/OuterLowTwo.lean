module

public import Erdos361.Exact.OuterLowData
import Erdos361.Exact.OuterSparseTwo

/-! # Primitive rows with at most two labels at low cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A two-label bound at the larger cutoff gives the required primitive pair. -/
theorem outer_low_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {k d : ℕ} (D : OuterLowData U S P a t k) (hd : k + 2 ≤ d) (hu : d ≤ outerPrimeLimit k)
    (hrow : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      (rowResidues (S n) d ⌊t * n⌋₊).card ≤ 2) : OuterProfileTwo U S t k := by
  obtain ⟨u, hunit, h⟩ := outer_sparse_unit D.hg (by omega) hrow
  exact ⟨d, u, hd, hu, hunit, h⟩

end Erdos361.Reciprocal
