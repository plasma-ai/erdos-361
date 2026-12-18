module

public import Erdos361.Exact.TenRoundLocal

/-!
# Confinement to the bands at three tenths

Write n = 110t. A point in the gap after the j-th band would admit
a completion to n by 10 - j distinct terms of the first band.
The margin D allows for the holes in that band.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The same bound through the midpoint includes two more bands for
the complementary cutoff. No restriction is needed on the larger terms. -/
theorem ten_local_half {A : Finset ℕ} {t D : ℕ} (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc (10 * t) (11 * t) \ A).card ≤ D)
    {x : ℕ} (hx : x ∈ A) (hhalf : x ≤ 55 * t) :
    x ≤ D ∨ (10 * t ≤ x + D ∧ x ≤ 11 * t + D) ∨
      (20 * t ≤ x + D ∧ x ≤ 22 * t + D) ∨ (30 * t ≤ x + D ∧ x ≤ 33 * t + D) ∨
      (40 * t ≤ x + D ∧ x ≤ 44 * t + D) ∨ (50 * t ≤ x + D ∧ x ≤ 55 * t) := by
  have h := ten_round_local_half (U := 10 * t) (V := 11 * t) (r := 0) (by omega)
    (by rwa [show 10 * (11 * t) = 110 * t by omega]) hD hH hx (by omega)
  omega

/-- At the lower cutoff, every term is within D of zero or one of
the three closed bands. -/
theorem ten_local {A : Finset ℕ} {t D : ℕ} (hA : A ⊆ Finset.Icc 1 (33 * t))
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc (10 * t) (11 * t) \ A).card ≤ D)
    {x : ℕ} (hx : x ∈ A) :
    x ≤ D ∨ (10 * t ≤ x + D ∧ x ≤ 11 * t + D) ∨
      (20 * t ≤ x + D ∧ x ≤ 22 * t + D) ∨ (30 * t ≤ x + D ∧ x ≤ 33 * t) := by
  have hx' := (Finset.mem_Icc.mp (hA hx)).2
  have := ten_local_half ha hD hH hx (by omega)
  omega

end Erdos361.Reciprocal
