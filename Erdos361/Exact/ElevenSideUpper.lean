module

public import Erdos361.Exact.FinalSwitchFloors
import Erdos361.Exact.ElevenSideUpperCount
import Erdos361.Exact.ElevenSideUpperEdge
import Erdos361.Exact.ElevenSideUpperGain
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The order-eleven upper bounds on either side of three tenths

The distance to the transition dominates the number of missing
multiples in the shorter prefix. At the complementary cutoff,
pairing above that prefix gives the same two size bounds below it.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The common bound for a prefix or its reflection, using the size
of the shorter prefix to force the label thresholds. -/
theorem eleven_ramp_bound {v N M m D : ℕ} {A P : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 220 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 390 * v)
    (hA : A ⊆ Icc 1 M) (ha : Avoids A (10 * v))
    (hm : m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 7)
    (hD : 10000 * ((multiplesInInterval N 11 \ A).card + 1) ≤ D) (hDv : 10000 * D ≤ v)
    (hlo : m * v + 100000 * D ≤ M) (hhi : M + 100 * D < (m + 1) * v)
    (hPA : P ⊆ A) (hP : P ⊆ Icc 1 N)
    (hsize : finalRampCount 11 m M (10 * v) ≤ A.card →
      3 * N ≤ 11 * P.card + 3 * v + 200 ∧ 4 * N ≤ 11 * P.card + 6 * v + 200) :
    A.card ≤ finalRampCount 11 m M (10 * v) + (if m = 3 then 3 else 4) := by
  by_contra! h
  have hcard : finalRampCount 11 m M (10 * v) ≤ A.card := by omega
  obtain ⟨h₂, h₃⟩ := hsize hcard
  have hedge := eleven_ramp_edge h11 hN₀ hN₁ hD hDv ha hPA hP h₂ h₃
  have hm' : m ≤ 10 := by omega
  obtain ⟨hc, htotal⟩ := eleven_side_count h11 hA hm' (by omega) (by omega) hhi hedge hcard
  have hf := eleven_side_feasible h11 hm' (by omega) hA ha hedge hc
  have hg := eleven_side_gain hm hf
  split at hg <;> split at h <;> omega

private theorem eleven_side_error {v N H : ℕ}
    (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v)
    (hh : 1000000000000 * (H + 1) + N ≤ 3 * v ∨ 1000000000000 * (H + 1) + 3 * v ≤ N) :
    ∃ D : ℕ, 10000 * (H + 1) ≤ D ∧ 10000 * D ≤ v ∧ 1000000 * D ≤ 1000000000000 * (H + 1) := by
  refine ⟨10000 * (H + 1), le_rfl, ?_, ?_⟩
  · rcases hh with h | h <;> linarith
  · linarith

/-- The shorter cutoff to the left of the three-tenths transition. -/
theorem eleven_side_upper_two {v N : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 11 \ A).card + 1) + N ≤ 3 * v) :
    A.card ≤ finalRampCount 11 2 N (10 * v) + 4 := by
  obtain ⟨D, hD, hDv, herr⟩ := eleven_side_error hN₀ hN₁ (Or.inl hh)
  refine eleven_ramp_bound (m := 2) h11 (by omega) (by omega) hA ha (by decide) hD hDv
    (by omega) (by omega) (Subset.refl _) hA ?_
  intro hsize
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

/-- The shorter cutoff to the right of the three-tenths transition. -/
theorem eleven_side_upper_three {v N : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 11 \ A).card + 1) + 3 * v ≤ N) :
    A.card ≤ finalRampCount 11 3 N (10 * v) + 3 := by
  obtain ⟨D, hD, hDv, herr⟩ := eleven_side_error hN₀ hN₁ (Or.inr hh)
  refine eleven_ramp_bound (m := 3) h11 (by omega) (by omega) hA ha (by decide) hD hDv
    (by omega) (by omega) (Subset.refl _) hA ?_
  intro hsize
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

/-- The reflected cutoff to the right of the three-tenths transition. -/
theorem eleven_side_upper_six {v N : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v)
    (hA : A ⊆ Icc 1 (10 * v - N - 1)) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 11 \ A).card + 1) + 3 * v ≤ N) :
    A.card ≤ finalRampCount 11 6 (10 * v - N - 1) (10 * v) + 4 := by
  obtain ⟨D, hD, hDv, herr⟩ := eleven_side_error hN₀ hN₁ (Or.inr hh)
  refine eleven_ramp_bound (m := 6) h11 (by omega) (by omega) hA ha (by decide) hD hDv
    (by omega) (by omega) inter_subset_left inter_subset_right ?_
  intro hsize
  have hp := outer_pairs (N := N) (by omega) hA ha
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

/-- The reflected cutoff to the left of the three-tenths transition. -/
theorem eleven_side_upper_seven {v N : ℕ} {A : Finset ℕ}
    (h11 : ¬ 11 ∣ 10 * v) (hN₀ : 295 * v ≤ 100 * N) (hN₁ : 100 * N ≤ 308 * v)
    (hA : A ⊆ Icc 1 (10 * v - N - 1)) (ha : Avoids A (10 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 11 \ A).card + 1) + N ≤ 3 * v) :
    A.card ≤ finalRampCount 11 7 (10 * v - N - 1) (10 * v) + 4 := by
  obtain ⟨D, hD, hDv, herr⟩ := eleven_side_error hN₀ hN₁ (Or.inl hh)
  refine eleven_ramp_bound (m := 7) h11 (by omega) (by omega) hA ha (by decide) hD hDv
    (by omega) (by omega) inter_subset_left inter_subset_right ?_
  intro hsize
  have hp := outer_pairs (N := N) (by omega) hA ha
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

end Erdos361.Reciprocal
