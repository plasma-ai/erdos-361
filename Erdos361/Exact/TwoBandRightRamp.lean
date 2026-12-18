module

public import Erdos361.Exact.ElevenSideUpper

/-!
# The order-eleven competitor at 83/280

The shorter cutoff lies below three tenths. Its distance from that
transition absorbs the cost of the missing multiples in both columns.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem two_band_right_ramp_low {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 11 ∣ n)
    (hl : 295 * n ≤ 1000 * N) (hu : 1000 * N ≤ 299 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 11 \ A).card + 1) + N ≤ 3 * (n / 10)) :
    A.card ≤ finalRampCount 11 2 N n + 4 := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  exact eleven_side_upper_two hp (by omega) (by omega) hA ha (by omega)

theorem two_band_right_ramp_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 11 ∣ n)
    (hl : 295 * n ≤ 1000 * N) (hu : 1000 * N ≤ 299 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 12 * ((multiplesInInterval N 11 \ (A ∩ Icc 1 N)).card + 1) + N ≤ 3 * (n / 10)) :
    A.card ≤ finalRampCount 11 7 (n - N - 1) n + 4 := by
  obtain ⟨v, rfl⟩ := (show 10 ∣ n by omega)
  have hle : (multiplesInInterval N 11 \ A).card ≤
      (multiplesInInterval N 11 \ (A ∩ Icc 1 N)).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
  exact eleven_side_upper_seven hp (by omega) (by omega) hA ha (by omega)

end Erdos361.Reciprocal
