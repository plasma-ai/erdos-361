module

public import Erdos361.Exact.ElevenSideUpper
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The order-eleven ramp above three eighths

Throughout the band the short cutoff is separated from the third
and fourth thresholds. At the reflection the sixth label is active
and the seventh absent. The same allowance for missing multiples
works at both endpoints.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem eighth_ramp_error {v H : ℕ} (hh : 1000000000000 * (H + 1) ≤ v) :
    ∃ D : ℕ, 10000 * (H + 1) ≤ D ∧ 10000000 * D ≤ v := by
  exact ⟨10000 * (H + 1), le_rfl, by linarith⟩

/-- The three active nonzero labels gain at most three terms. -/
theorem eighth_ramp_upper_three {v N : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 375 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 390 * v)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 11 \ A).card + 1) ≤ v) :
    A.card ≤ finalRampCount 11 3 N (10 * v) + 3 := by
  obtain ⟨D, hD, hDv⟩ := eighth_ramp_error hh
  refine eleven_ramp_bound (m := 3) h11 (by omega) hN₁ hA ha (by decide) hD
    (by omega) (by omega) (by omega) (Subset.refl _) hA ?_
  intro hsize
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

/-- Pairing at the reflected cutoff gives the prefix size required
for the six active nonzero labels to gain at most four terms. -/
theorem eighth_ramp_upper_six {v N : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 375 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 390 * v)
    (hA : A ⊆ Icc 1 (10 * v - N - 1)) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 11 \ A).card + 1) ≤ v) :
    A.card ≤ finalRampCount 11 6 (10 * v - N - 1) (10 * v) + 4 := by
  obtain ⟨D, hD, hDv⟩ := eighth_ramp_error hh
  refine eleven_ramp_bound (m := 6) h11 (by omega) hN₁ hA ha (by decide) hD
    (by omega) (by omega) (by omega) inter_subset_left inter_subset_right ?_
  intro hsize
  have hp := outer_pairs (N := N) (by omega) hA ha
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

end Erdos361.Reciprocal
