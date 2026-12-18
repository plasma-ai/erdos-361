module

public import Erdos361.Exact.CriticalShape
public import Erdos361.Exact.Davis
import Erdos361.Exact.CriticalInterval
import Erdos361.Exact.CriticalMultiples
import Erdos361.Exact.MixedCount
import Erdos361.Exact.MixedNear
import Erdos361.Exact.MixedResidues

/-!
# Exact reciprocal cutoffs from the three critical shapes

When k is below the least nondivisor, the same construction works at
both endpoints. A single upper bound at the inclusive endpoint suffices.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each of the three finite alternatives gives the same upper bound. -/
theorem critical_upper {A : Finset ℕ} {k N n : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hq : k < leastNondivisor n)
    (hA : A ⊆ Finset.Icc 1 N) (hav : Avoids A n) (hshape : CriticalShape k N n A) :
    A.card ≤ N - intervalFloor k n + k - 2 := by
  cases hshape with
  | interval hroom =>
    exact critical_interval_upper hk hn hA hav rfl rfl hroom
  | multiples hsize hholes =>
    exact critical_multiples_upper_of_dense hk hn hq hA hav hsize hholes
  | mixed hk3 hcop hN hholes hnear =>
    have hterms := mixed_near (A := A) hk3 hn rfl hnear
    obtain ⟨hmod, hdef⟩ := mixed_deficits hk3 hn hcop hA hav hN hholes hterms
    exact mixed_count hk3 hn hN hA hmod hdef

/-- At both reciprocal cutoffs Davis's formula follows if every larger
avoiding set at the inclusive endpoint satisfies one of the three alternatives. -/
theorem davis_critical_of_shapes {k n : ℕ} (hk : 2 ≤ k)
    (hn : max (k * k * k + 1) (2 * k * (k + 1)) ≤ n) (hq : k < leastNondivisor n)
    (hshape : ∀ A ⊆ Finset.Icc 1 (n / k), Avoids A n →
      n / k - intervalFloor k n + k - 2 < A.card → CriticalShape k (n / k) n A) :
    strictMaximumSize k n = davisValue k n ((n - 1) / k) ∧
      maximumSize (1 / (k : ℚ)) n = davisValue k n (n / k) := by
  have hk0 : 0 < k := by omega
  have heq : n = k * (n / k) := (Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor hk0 hq)).symm
  have hupper : maximumSize (1 / (k : ℚ)) n ≤ n / k - intervalFloor k n + k - 2 := by
    rw [maximumSize_eq_intervalMaximumSize]
    apply intervalMaximumSize_le
    intro A hA hav
    by_contra! hlarge
    exact (Nat.not_le_of_lt hlarge) (critical_upper hk heq hq hA hav (hshape A hA hav hlarge))
  obtain ⟨hs, hi⟩ := davis_lower hk0 hn
  refine ⟨le_antisymm ?_ hs, le_antisymm ?_ hi⟩
  · rw [davisValue, ite_eq_right (by omega : k ≠ 1), ite_eq_right (Nat.not_le_of_gt hq)]
    exact (strictMaximumSize_le_maximumSize k n).trans hupper
  · rw [davisValue, ite_eq_right (by omega : k ≠ 1), ite_eq_right (Nat.not_le_of_gt hq)]
    exact hupper

end Erdos361.Reciprocal
