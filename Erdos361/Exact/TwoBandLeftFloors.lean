module

public import Erdos361.Exact.TwoBandLeftFinite
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rounding the two-band table through two sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Every fixed cutoff below two sevenths eventually loses at least
six sites at the top of the second band. -/
private theorem two_band_left_drop {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n → s ≠ 2 / 7 → 6 ≤ 2 * (n / 7) - ⌊s * n⌋₊ := by
  rcases hu.eq_or_lt with h | h
  · exact Eventually.of_forall fun _ _ hh => (hh h).elim
  obtain ⟨L, hL⟩ := exists_nat_gt (6 / (2 / 7 - s))
  filter_upwards [eventually_ge_atTop L] with n hn
  intro hd _
  have hgap := (div_lt_iff₀ (sub_pos.mpr h)).mp (hL.trans_le (Nat.cast_le.mpr hn))
  have hfloor := Nat.floor_le (mul_nonneg (show 0 ≤ s by linarith) (Nat.cast_nonneg n))
  have h₇ : 7 * (n / 7) = n := by omega
  have hr : 7 * ((n / 7 : ℕ) : ℝ) = n := by exact_mod_cast h₇
  have : 6 + ⌊s * n⌋₊ ≤ 2 * (n / 7) := by
    exact_mod_cast (show 6 + (⌊s * n⌋₊ : ℝ) ≤ 2 * ((n / 7 : ℕ) : ℝ) by linarith)
  omega

/-- At the tie the two bands win below, and the interval wins above.
Its extra site appears exactly when eight divides the target. -/
private theorem two_band_left_tie {n : ℕ} (hd : 420 ∣ n) (hn : 10000 ≤ n) :
    twoBandLeftLow (79 / 280) ⌊((79 : ℝ) / 280) * n⌋₊ n = ⌊((79 : ℝ) / 280) * n⌋₊ -
      13 * n / 56 + 8 ∧
    twoBandLeftHigh (79 / 280) (n - ⌊(1 - (79 : ℝ) / 280) * n⌋₊ - 1) n =
      (15 * n + 55) / 56 + (if 8 ∣ n then 2 else 1) := by
  have hl : ⌊((79 : ℝ) / 280) * n⌋₊ = 79 * n / 280 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (79 * n) 280
  have hu : ⌊(1 - (79 : ℝ) / 280) * n⌋₊ = 201 * n / 280 := by
    rw [show (1 : ℝ) - 79 / 280 = 201 / 280 by norm_num, div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (201 * n) 280
  simp only [twoBandLeftLow, twoBandLeftHigh, ite_true, twoBandLow, twoBandHigh, hl, hu]
  obtain ⟨w, rfl⟩ := hd
  rcases show w % 2 = 0 ∨ w % 2 = 1 by omega with h | h <;> split_ifs <;> omega

theorem two_band_left_floors {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7) :
    ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      twoBandLeftLow s ⌊s * n⌋₊ n =
        ⌊s * n⌋₊ - 13 * n / 56 + (if s = 2 / 7 then 4 else 8) ∧
      twoBandLeftHigh s (n - ⌊(1 - s) * n⌋₊ - 1) n =
        (15 * n + 55) / 56 + (if s = 79 / 280 ∧ 8 ∣ n then 2 else 1) := by
  filter_upwards [two_band_left_drop hl hu, eventually_ge_atTop 10000] with n hh hn
  intro hd
  by_cases hs : s = 79 / 280
  · subst s
    simpa only [ite_eq_right (by norm_num : (79 : ℝ) / 280 ≠ 2 / 7), true_and,
      eq_self] using two_band_left_tie hd hn
  simp only [twoBandLeftLow, twoBandLeftHigh, hs, false_and, ite_false, twoBandLow, twoBandHigh]
  have h₇ : 7 * (n / 7) = n := by omega
  constructor
  · rcases hu.eq_or_lt with rfl | ht
    · have he : ⌊((2 : ℝ) / 7) * n⌋₊ = 2 * n / 7 := by
        rw [div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (2 * n) 7
      rw [he, ite_eq_left rfl]
      split_ifs <;> omega
    · have h := hh hd ht.ne
      have hb := Nat.floor_mono (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n))
      rw [div_mul_eq_mul_div, show ⌊(79 : ℝ) * n / 280⌋₊ = 79 * n / 280 by
        simpa using Nat.floor_div_eq_div (K := ℝ) (79 * n) 280] at hb
      rw [ite_eq_right ht.ne]
      split_ifs <;> omega
  · have hb := Nat.floor_mono (mul_le_mul_of_nonneg_right
      (show 5 / 7 ≤ 1 - s by linarith) (Nat.cast_nonneg n))
    rw [div_mul_eq_mul_div, show ⌊(5 : ℝ) * n / 7⌋₊ = 5 * n / 7 by
      simpa using Nat.floor_div_eq_div (K := ℝ) (5 * n) 7] at hb
    omega

end Erdos361.Reciprocal
