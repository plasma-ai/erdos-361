module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Algebra.Group.Nat.Even
import Erdos361.Exact.BandHighLower
import Mathlib.Tactic.Linarith

/-!
# Rounding at the complementary reciprocal cutoff

Write n = kD. The first term of the witness usually rounds n / (k + 1)
up. For odd order k + 1, a remainder of one or two allows the preceding
term as well.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The additional term allowed by a small remainder at odd order. -/
def complementBonus (k n : ℕ) : ℕ :=
  if Odd (k + 1) ∧ (n % (k + 1) = 1 ∨ n % (k + 1) = 2) then 1 else 0

/-- The first term of the interval in the lower construction. -/
def complementStart (k n : ℕ) : ℕ :=
  n / (k + 1) + if n % (k + 1) = 0 ∨ (Odd (k + 1) ∧ n % (k + 1) ≤ 2) then 0 else 1

/-- Rounding the lower endpoint up complements rounding D / (k + 1) down. -/
theorem complement_value {k n D : ℕ} (hk : 3 ≤ k) (hn : n = k * D) :
    n / 2 - complementStart k n + 1 =
      n / 2 - D + 1 + D / (k + 1) + complementBonus k n := by
  have hhalf := Nat.mul_le_mul_right D hk
  have hr : 0 < k + 1 := Nat.succ_pos k
  have hnonneg := Nat.zero_le (D / (k + 1))
  have hsum : (k + 1) * (n / (k + 1) + D / (k + 1)) + n % (k + 1) + D % (k + 1) =
      (k + 1) * D := by
    linarith only [hn, Nat.mod_add_div n (k + 1), Nat.mod_add_div D (k + 1)]
  have hle : n / (k + 1) + D / (k + 1) ≤ D :=
    Nat.le_of_mul_le_mul_left (by omega) hr
  have hlt : D < n / (k + 1) + D / (k + 1) + 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := k + 1)
    rw [Nat.mul_add]
    have := Nat.mod_lt D hr
    have := Nat.mod_lt n hr
    omega
  unfold complementStart complementBonus
  by_cases hz : n % (k + 1) = 0
  · have h : D < n / (k + 1) + D / (k + 1) + 1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := k + 1)
      rw [Nat.mul_succ]
      have := Nat.mod_lt D hr
      omega
    simp [hz]
    omega
  have h : n / (k + 1) + D / (k + 1) < D :=
    Nat.lt_of_mul_lt_mul_left (a := k + 1) (by omega)
  by_cases ho : Odd (k + 1)
  · simp only [ho, true_and]
    split <;> split <;> omega
  · simp [ho, hz]
    omega

/-- At the strict upper cutoff, the lower construction already attains
the complementary count. -/
theorem complement_lower {k n D : ℕ} (hk : 3 ≤ k) (hn : n = k * D)
    (he : 2 ∣ n) (hD : 10 * (k + 1) ≤ D) :
    n / 2 - complementStart k n + 1 ≤ intervalMaximumSize (n - D - 1) n := by
  have htop : n / (k + 1) + 1 < D := by
    apply Nat.lt_of_mul_lt_mul_left (a := k + 1)
    linarith only [Nat.mul_div_le n (k + 1), hn, hD, hk]
  have hlow : 2 ≤ n / (k + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    linarith only [Nat.mul_le_mul_right D hk, hD, hn, hk]
  apply band_high_lower_general hk (Nat.mul_div_cancel' he).symm _ hn.ge
  · unfold complementStart
    omega
  · unfold complementStart
    split
    · rename_i h
      simp only [Nat.add_zero]
      have := Nat.mod_add_div n (k + 1)
      rcases h with hz | ⟨⟨s, hs⟩, hr⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (Nat.lt_mul_div_succ n (Nat.succ_pos k)).le
  · unfold complementStart
    split <;> omega

end Erdos361.Reciprocal
