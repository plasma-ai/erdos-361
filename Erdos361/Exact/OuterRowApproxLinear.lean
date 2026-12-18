module

public import Erdos361.Exact.OuterRowApproxData
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform rounding bounds for the linear rows of the outer table -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {k N n : ℕ} {s : ℝ}

private theorem outer_quotient_linear (M : ℕ) (x : ℝ) {q : ℕ} (hq : 0 < q) :
    |((M / q : ℕ) : ℝ) - x / q| ≤ |(M : ℝ) - x| + 1 := by
  have hd : |(M : ℝ) / q - x / q| ≤ |(M : ℝ) - x| := by
    rw [← sub_div, abs_div]
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hq)
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  rw [abs_le] at hd ⊢
  constructor <;> linarith [Nat.floor_le (show 0 ≤ (M : ℝ) / q by positivity),
    Nat.lt_floor_add_one ((M : ℝ) / q)]

/-- The cutoff occurs twice in the prime count. Each of the three
integer divisions costs at most one site. -/
private theorem outer_prime_linear {p : ℕ} (hl : n / (k + 1) ≤ N) (hp : k + 2 ≤ p) :
    |(outerPrimeCount p N n : ℝ) - (2 * s - 1 / ((p : ℝ) - 1)) / p * n| ≤
      2 * |(N : ℝ) - s * n| + 3 := by
  have hp₀ : 0 < p := by omega
  have hp₁ : 1 ≤ p := by omega
  have hfit : n / (p - 1) ≤ (N + n) / p := by
    have hsmall : n / (p - 1) ≤ N :=
      (Nat.div_le_div_left (by omega) (Nat.succ_pos k)).trans hl
    apply (Nat.le_div_iff_mul_le hp₀).mpr
    rw [mul_comm, show p = 1 + (p - 1) by omega, add_mul, one_mul]
    simpa only [Nat.add_sub_cancel_left] using Nat.add_le_add hsmall (Nat.mul_div_le n (p - 1))
  have h₁ := outer_quotient_linear N (s * n) hp₀
  have h₂ := outer_quotient_linear (N + n) (s * n + n) hp₀
  have h₃ := outer_quotient_linear n n (by omega : 0 < p - 1)
  rw [Nat.cast_add, add_sub_add_right_eq_sub] at h₂
  rw [Nat.cast_sub hp₁, Nat.cast_one, sub_self, abs_zero, zero_add] at h₃
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hline : (2 * s - 1 / ((p : ℝ) - 1)) / p * n =
      s * n / p + (s * n + n) / p - (n : ℝ) / (p - 1) := by
    have : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
    field_simp
    ring
  rw [outerPrimeCount, Nat.cast_add, Nat.cast_sub hfit, hline]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- Each non-active row has the same leading term in the two columns
after removing the complementary pairs from the upper column. -/
theorem outer_row_linear {r : OuterRow} (hl : n / (k + 1) ≤ N)
    (hr : r.Valid k s n) (hne : r ≠ .active) :
    |(r.low k N n : ℝ) - r.slope k s * n| ≤ 2 * |(N : ℝ) - s * n| + (4 * (k : ℝ) + 20) ∧
    |(r.high k N n : ℝ) - (((n / 2 - N : ℕ) : ℝ) + r.slope k s * n)| ≤
      2 * |(N : ℝ) - s * n| + (4 * (k : ℝ) + 20) := by
  have hE := abs_nonneg ((N : ℝ) - s * n)
  have hk := Nat.cast_nonneg (α := ℝ) k
  cases r with
  | active => contradiction
  | plateau =>
    have h₁ := outer_quotient_linear n n (show 0 < k + 1 by omega)
    have h₂ := outer_quotient_linear n n (show 0 < k + 2 by omega)
    simp only [sub_self, abs_zero, zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      abs_le] at h₁ h₂
    have hdiff : n / (k + 2) ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hline : bandBaseline k * n = (n : ℝ) / (k + 1) - (n : ℝ) / (k + 2) := by
      unfold bandBaseline
      field_simp
      ring
    have hcorr : (((k + 2) / 2 : ℕ) : ℝ) + ((k + 1 - 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 3 := by
      exact_mod_cast (show (k + 2) / 2 + (k + 1 - 2) ≤ 2 * k + 3 by omega)
    have hpos := Nat.cast_nonneg (α := ℝ) ((k + 2) / 2)
    have hpos' := Nat.cast_nonneg (α := ℝ) (k + 1 - 2)
    simp only [OuterRow.low, OuterRow.high, OuterRow.slope, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hdiff, hline, abs_le]
    constructor <;> constructor <;> linarith
  | power q =>
    have hq : 2 ≤ q := by have := hr.1; omega
    have hq' : (2 : ℝ) ≤ q ∧ (q : ℝ) ≤ k + 3 := by exact_mod_cast And.intro hq hr.2.1
    have h := abs_le.mp (outer_quotient_linear N (s * n) (by omega : 0 < q))
    simp only [OuterRow.low, OuterRow.high, OuterRow.slope, div_mul_eq_mul_div,
      Nat.cast_sub (hq.trans (Nat.le_add_left q (N / q))), Nat.cast_add, Nat.cast_ofNat, abs_le]
    constructor <;> constructor <;> linarith
  | prime p =>
    have hp := hr.2.1
    have h := abs_le.mp (outer_prime_linear (s := s) hl hp)
    have hbit : outerPrimeAdjust p n ≤ 1 := by unfold outerPrimeAdjust; omega
    have hbit' : (outerPrimeAdjust p n : ℝ) ≤ 1 := by exact_mod_cast hbit
    have hbound : p ≤ 2 * k + 1 := by
      have hmax := hr.2.2.1
      unfold outerPrimeLimit at hmax
      split at hmax <;> omega
    have hhalf : ((p / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show p / 2 ≤ k by omega)
    have hpos := Nat.cast_nonneg (α := ℝ) (p / 2)
    have hpos' := Nat.cast_nonneg (α := ℝ) (outerPrimeAdjust p n)
    simp only [OuterRow.low, OuterRow.high, OuterRow.slope, outerPrimeLow, outerPrimeHigh,
      Nat.cast_sub (show outerPrimeAdjust p n ≤ outerPrimeCount p N n + p / 2 by omega),
      Nat.cast_sub (show outerPrimeAdjust p n ≤ n / 2 - N + outerPrimeCount p N n + 1 by omega),
      Nat.cast_add, Nat.cast_one, abs_le]
    constructor <;> constructor <;> linarith

end Erdos361.Reciprocal
