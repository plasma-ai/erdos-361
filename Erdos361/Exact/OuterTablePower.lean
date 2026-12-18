module

public import Erdos361.Exact.OuterTableRows
import Mathlib.Data.Nat.Prime.Basic

/-! # The cutoff for composite orders in the outer table -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- For a composite order at least eight, removing its smallest prime factor
leaves a cofactor at least three. Hence the largest possible step is at most `k`. -/
theorem outer_table_power {k q : ℕ} {s : ℝ} (hk : 6 ≤ k) (hu : s < 1 / (k : ℝ))
    (hl : k + 2 ≤ q) (hq : q ≤ k + 3) (hp : ¬ q.Prime) :
    ∃ p : ℕ, 1 < p ∧ p ∣ q ∧ ((q - q / p : ℕ) : ℝ) * s < 1 := by
  have hd := Nat.minFac_dvd q
  refine ⟨q.minFac, (Nat.minFac_prime (by omega)).one_lt, hd, ?_⟩
  have hdiv : 3 ≤ q / q.minFac := by
    by_contra! h
    have h₂ : q / q.minFac ≤ 2 := by omega
    have h₄ := Nat.mul_le_mul ((Nat.minFac_le_div (by omega) hp).trans h₂) h₂
    rw [Nat.mul_div_cancel' hd] at h₄
    omega
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs).trans_lt zero_lt_one
  have hstep : ((q - q / q.minFac : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hstep hs).trans_lt
    ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))).mp hu)

end Erdos361.Reciprocal
