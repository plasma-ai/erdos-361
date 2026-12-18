module

public import Erdos361.Exact.BandCountLower

/-! # The reciprocal witness persists above the endpoint -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At V = n/k the two-interval witness takes k-2 low terms.
The same witness remains available when the endpoint increases. -/
theorem band_plateau_lower {k n V M u : ℕ} (hk : 2 ≤ k) (hn : n = (k + 1) * u)
    (hV : n = k * V) (hM : V ≤ M) (hbig : 2 * k ≤ u) :
    V - u + (k + 1) / 2 + (k - 2) ≤ intervalMaximumSize M n := by
  have hu : u ≤ V := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    rw [← hV, hn, Nat.add_mul]
    exact Nat.le_add_right _ _
  have htri : (k - 2) * (k - 2 + 1) / 2 < n - k * V + (k - 1) * k / 2 := by
    have heq : (k - 1) * k = (k - 2) * (k - 1) + 2 * (k - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk, Nat.mul_comm]
    rw [show k - 2 + 1 = k - 1 by omega]
    omega
  have h := band_lower hk hn (by omega : k ≤ V) hu hV.ge (by omega) htri
  apply le_trans (show V - u + (k + 1) / 2 + (k - 2) ≤ intervalMaximumSize V n by omega)
  apply intervalMaximumSize_le
  intro A hA ha
  exact le_intervalMaximumSize (hA.trans (Finset.Icc_subset_Icc_right hM)) ha

end Erdos361.Reciprocal
