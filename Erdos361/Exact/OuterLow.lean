module

public import Erdos361.Exact.OuterLowReduce
import Erdos361.Exact.OuterLowTops
import Erdos361.Exact.OuterTwoReturn

/-! # Classification at small least elements in bands six through nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Primitivity and a competitive mass at a small least element force
the prefix through the original cutoff into two residue classes. -/
theorem outer_low {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k)
    (hg : OuterGcd U S s) (hk : k ≤ 9) (ha : ¬ OuterLargeScale k a s)
    (h9 : k = 9 → ∀ᶠ n : ℕ in U, 11 ∣ n) : OuterProfileTwo U S s k := by
  have L := outer_low_data D hg hk h9
  rcases outer_low_split L with ⟨d, hd, hdiv, hc⟩ | R
  · let : NeZero d := ⟨hd.ne'⟩
    exact outer_two_return hg (le_max_left _ _) (outer_low_tops L hdiv hc)
  · exact (outer_low_not_residual D hk ha L.hdiv R).elim

end Erdos361.Reciprocal
