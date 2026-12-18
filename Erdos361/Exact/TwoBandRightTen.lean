module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.TenLower
import Erdos361.Exact.TenRiseFinite
import Erdos361.Exact.TenRiseReflected

/-!
# The three-band alternative at 921/3080

With n = 110t the cutoff removes 33t - N sites from the last band.
The reflected count stays at 28t + 1 because the missing sites add
the same number of complementary pairs.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem two_band_right_ten_low {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 298 * n ≤ 1000 * N) (hu : 10000 * N ≤ 2995 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 12 * (Ioc (n / 11) (n / 10) \ A).card ≤ n) :
    A.card ≤ N - 27 * n / 110 + 7 := by
  obtain ⟨t, rfl⟩ := (by decide : 110 ∣ 4620).trans hd
  rw [show 110 * t / 11 = 10 * t by omega, show 110 * t / 10 = 11 * t by omega] at hh
  by_contra! h
  have := ten_rise_low (z := 33 * t - N) (D := t / 1000000)
    (by omega) (by omega) (by omega) (by omega) hA ha (by omega) (by omega)
  omega

theorem two_band_right_ten_high {n N : ℕ} {A : Finset ℕ}
    (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 298 * n ≤ 1000 * N) (_hu : 10000 * N ≤ 2995 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 12 * (Ioc (n / 11) (n / 10) \ (A ∩ Icc 1 N)).card ≤ n) :
    A.card ≤ n / 2 - 27 * n / 110 + 1 := by
  obtain ⟨t, rfl⟩ := (by decide : 110 ∣ 4620).trans hd
  rw [show 110 * t / 11 = 10 * t by omega, show 110 * t / 10 = 11 * t by omega] at hh
  have hle : (Ioc (10 * t) (11 * t) \ A).card ≤
      (Ioc (10 * t) (11 * t) \ (A ∩ Icc 1 N)).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) inter_subset_left)
  by_contra! h
  have := ten_rise_high (D := t / 1000000) hA ha (by omega) (by omega)
    (by omega) (by omega) (by omega)
  omega

theorem two_band_right_ten_lower {n N : ℕ} (hd : 4620 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 298 * n ≤ 1000 * N) (hu : 10000 * N ≤ 2995 * n) :
    N - 27 * n / 110 + 7 ≤ intervalMaximumSize N n := by
  have hd' := (by decide : 110 ∣ 4620).trans hd
  have hw := ten_lower_near (M := N) hd' (by omega) (by omega)
  obtain ⟨t, rfl⟩ := hd'
  simp only [tenLowerValue] at hw
  split_ifs at hw <;> omega

end Erdos361.Reciprocal
