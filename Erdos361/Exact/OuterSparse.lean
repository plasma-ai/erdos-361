module

public import Erdos361.Exact.OuterProfileData
import Erdos361.Exact.OuterSparseCoupled
import Erdos361.Exact.OuterSparseDense
import Erdos361.Exact.OuterSparseFreeze
import Erdos361.Exact.OuterSparseHigh
import Erdos361.Exact.OuterSparseScalar
import Erdos361.Exact.OuterSparseSupport

/-! # The small-minimum alternative for all outer bands of index at least ten -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A competitive primitive prefix below the large-minimum threshold
occupies zero and one unit class in a fixed missing quotient. -/
theorem outer_sparse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k)
    (hg : OuterGcd U S s) (hk : 10 ≤ k) (ha : ¬ OuterLargeScale k a s) :
    OuterProfileTwo U S s k := by
  by_cases hsp : ∀ᶠ n in U, SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2)
  · have he : ∀ᶠ n in U, OuterExceptional (S n) n s k := by
      rcases le_or_gt k 17 with hu | hl
      · exact outer_sparse_coupled D hk hu ha hsp
      rcases le_or_gt k 132 with hu | hl'
      · exact outer_sparse_scalar D hl hu ha hsp
      exact (outer_sparse_high D hl' ha hsp).elim
    rcases outer_sparse_freeze D hk hg he with h | ⟨d, hd⟩
    · exact h
    exact outer_sparse_support D hk hg hsp hd
  exact outer_sparse_dense D hg hk (Ultrafilter.eventually_not.mpr hsp)

end Erdos361.Reciprocal
