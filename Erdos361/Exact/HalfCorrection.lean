module

public import Erdos361.Exact.HalfMiddleExact
public import Erdos361.Exact.SevenEndpoint
public import Erdos361.Exact.TriangularEstimate
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The square-root correction near one half -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Below one half rounding the cutoff changes the triangular budget
by at most two. At and above one half both corrections vanish. -/
theorem half_count_approx {c : ℝ} (hc : 1 / 3 < c) :
    ∀ᶠ n : ℕ in atTop, 6 ∣ n →
      |((min ⌊c * n⌋₊ (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * ⌊c * n⌋₊) : ℕ) : ℝ) -
        ((min c (1 / 2) - 1 / 3) * n + Real.sqrt (2 * ((1 - 2 * c) * n)))| ≤ 10 := by
  refine Eventually.of_forall fun n h6 => ?_
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h2 : ((n / 2 : ℕ) : ℝ) = 1 / 2 * n := by
    linarith [show 2 * ((n / 2 : ℕ) : ℝ) = n by exact_mod_cast (show 2 * (n / 2) = n by omega)]
  have h3 : ((n / 3 : ℕ) : ℝ) = 1 / 3 * n := by
    linarith [show 3 * ((n / 3 : ℕ) : ℝ) = n by exact_mod_cast (show 3 * (n / 3) = n by omega)]
  have hmin : n / 3 ≤ min ⌊c * n⌋₊ (n / 2) :=
    le_min (Nat.le_floor (h3.le.trans (mul_le_mul_of_nonneg_right hc.le hn))) (by omega)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hmin, Nat.cast_one, h3]
  rcases le_total c (1 / 2) with h | h
  · have hlo := Nat.floor_le (mul_nonneg (show 0 ≤ c by linarith) hn)
    have hhi := Nat.lt_floor_add_one (c * n)
    have hm : ⌊c * n⌋₊ ≤ n / 2 :=
      Nat.cast_le.mp (hlo.trans ((mul_le_mul_of_nonneg_right h hn).trans h2.ge))
    have hx : 0 ≤ (1 - 2 * c) * n := mul_nonneg (by linarith) hn
    have hgap : |((n - 2 * ⌊c * n⌋₊ : ℕ) : ℝ) - (1 - 2 * c) * n| ≤ 2 := by
      rw [Nat.cast_sub (show 2 * ⌊c * n⌋₊ ≤ n by omega), Nat.cast_mul, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := triangularInverse_approx hx hgap
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)] at ht
    rw [min_eq_left hm, min_eq_left h]
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hm : n / 2 ≤ ⌊c * n⌋₊ :=
      Nat.le_floor (h2.le.trans (mul_le_mul_of_nonneg_right h hn))
    have hx : 2 * ((1 - 2 * c) * n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
    rw [min_eq_right hm, min_eq_right h, h2, show n - 2 * ⌊c * n⌋₊ = 0 by omega,
      show triangularInverse 0 = 0 by simp [triangularInverse], Nat.cast_zero,
      Real.sqrt_eq_zero_of_nonpos hx]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The estimate includes both fixed transition points on multiples of thirty. -/
theorem maximumSizeReal_half_middle_thirty_approx {c : ℝ} (hl : 11 / 24 ≤ c) (hu : c ≤ 13 / 24) :
    ∀ᶠ n : ℕ in atTop, 30 ∣ n →
      |(maximumSizeReal c n : ℝ) -
        ((min c (1 / 2) - 1 / 3) * n + Real.sqrt (2 * ((1 - 2 * c) * n)))| ≤ 10 := by
  have h : ∀ᶠ n in atTop, 30 ∣ n → maximumSizeReal c n =
      min ⌊c * n⌋₊ (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * ⌊c * n⌋₊) := by
    rcases hl.eq_or_lt with rfl | hl
    · filter_upwards [seven_endpoint_real] with n hn
      intro h30
      have he : ⌊(11 : ℝ) / 24 * n⌋₊ = 11 * n / 24 := by
        rw [div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (11 * n) 24
      rw [he, min_eq_left (show 11 * n / 24 ≤ n / 2 by omega)]
      exact (hn h30).1
    rcases hu.eq_or_lt with rfl | hu
    · filter_upwards [seven_endpoint_real] with n hn
      intro h30
      have he : ⌊(13 : ℝ) / 24 * n⌋₊ = 13 * n / 24 := by
        rw [div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (13 * n) 24
      rw [(hn h30).2, he, min_eq_right (show n / 2 ≤ 13 * n / 24 by omega),
        show n - 2 * (13 * n / 24) = 0 by omega,
        show triangularInverse 0 = 0 by simp [triangularInverse]]
      omega
    exact maximumSizeReal_half_middle_thirty hl hu
  filter_upwards [h, half_count_approx (show 1 / 3 < c by linarith)] with n he ha
  intro h30
  rw [he h30]
  exact ha (by omega)

/-- The estimate throughout the open half interval on multiples of six. -/
theorem maximumSizeReal_half_approx {c : ℝ} (hl : 17 / 36 < c) (hu : c < 19 / 36) :
    ∀ᶠ n : ℕ in atTop, 6 ∣ n →
      |(maximumSizeReal c n : ℝ) -
        ((min c (1 / 2) - 1 / 3) * n + Real.sqrt (2 * ((1 - 2 * c) * n)))| ≤ 10 := by
  filter_upwards [maximumSizeReal_half_exact hl hu, half_count_approx (show 1 / 3 < c by linarith)]
    with n he ha
  intro h6
  rw [he h6]
  exact ha h6

end Erdos361.Reciprocal
