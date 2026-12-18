module

public import Erdos361.Exact.ElevenSideUpper
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The order-eleven ramp on the fourth band

Between 2/9 and 19/80 the shorter cutoff has two active nonzero
labels and its reflection has seven. The distance to the nearest
label threshold absorbs the cost of the missing multiples.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fourth_local_eleven_error {v H : ℕ} (hn : 10 ^ 24 ≤ 10 * v)
    (hh : 10 ^ 18 * H ≤ 10 * v) :
    ∃ D : ℕ, 10000 * (H + 1) ≤ D ∧ 10000000 * D ≤ v := by
  refine ⟨10000 * (H + 1), le_rfl, ?_⟩
  norm_num at hn hh
  linarith

theorem fourth_local_eleven_low {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 11 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hl : 220 * n ≤ 1000 * N) (hu : 1000 * N ≤ 240 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 18 * (multiplesInInterval N 11 \ A).card ≤ n) :
    A.card ≤ finalRampCount 11 2 N n + 4 := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  obtain ⟨D, hD, hDv⟩ := fourth_local_eleven_error hn hh
  refine eleven_ramp_bound (m := 2) hp (by omega) (by omega) hA ha (by decide) hD
    (by omega) (by omega) (by omega) (Subset.refl _) hA ?_
  intro hsize
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

theorem fourth_local_eleven_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 11 ∣ n) (hn : 10 ^ 24 ≤ n)
    (hl : 220 * n ≤ 1000 * N) (hu : 1000 * N ≤ 240 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * (multiplesInInterval N 11 \ A).card ≤ n) :
    A.card ≤ finalRampCount 11 7 (n - N - 1) n + 4 := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  obtain ⟨D, hD, hDv⟩ := fourth_local_eleven_error hn hh
  refine eleven_ramp_bound (m := 7) hp (by omega) (by omega) hA ha (by decide) hD
    (by omega) (by omega) (by omega) inter_subset_left inter_subset_right ?_
  intro hsize
  have hpair := outer_pairs (N := N) (by omega) hA ha
  norm_num [finalRampCount, sum_range_succ, show 10 * v / 10 = v by omega] at hsize
  constructor <;> omega

end Erdos361.Reciprocal
