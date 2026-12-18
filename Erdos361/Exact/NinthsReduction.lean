module

public import Erdos361.Exact.NinthsTransfer
public import Erdos361.Exact.NinthsReal
import Erdos361.Exact.NinthsFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reducing the interval on multiples of 210 to a single endpoint -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The cutoff in the reflected column is the shorter of the two
prefixes at four ninths. The same prefix controls every larger N. -/
theorem ninths_interval_of_profile (hc : NinthsProfile) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n → ∀ N : ℕ, n - 5 * n / 9 - 1 ≤ N → 2 * N + 6 ≤ n →
      intervalMaximumSize N n = N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      intervalMaximumSize (n - N - 1) n = n / 6 + 1 := by
  filter_upwards [ninths_endpoint_stable hc, eventually_ge_atTop (10 ^ 20)] with n h hn
  exact fun hd _ hl hu => ninths_of_dense hd hn rfl hl hu (h hd)

theorem ninths_real_of_profile (hc : NinthsProfile) {s : ℝ} (hl : 4 / 9 ≤ s)
    (hu : s ≤ 11 / 24) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊) ∧
      maximumSizeReal (1 - s) n = n / 6 + 1 := by
  filter_upwards [ninths_interval_of_profile hc, eventually_ge_atTop 120] with n h hn
  intro hd
  let M := ⌊s * n⌋₊
  let H := ⌊(1 - s) * n⌋₊
  have hm : 4 * n / 9 ≤ M := by
    have hfloor : ⌊(4 : ℝ) / 9 * n⌋₊ = 4 * n / 9 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (4 * n) 9
    rw [← hfloor]
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n))
  have hh : H ≤ 5 * n / 9 := by
    have hfloor : ⌊(5 : ℝ) / 9 * n⌋₊ = 5 * n / 9 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (5 * n) 9
    rw [← hfloor]
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hmn : 24 * M ≤ 11 * n := by
    have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ s) (Nat.cast_nonneg n))
    exact_mod_cast (show 24 * (M : ℝ) ≤ 11 * n by
      unfold M
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)])
  have hhn : 13 * n < 24 * (H + 1) := by
    have hf : (1 - s) * n < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show 13 * (n : ℝ) < 24 * ((H : ℝ) + 1) by
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)])
  refine ⟨(h hd M (by omega) (by omega)).1, ?_⟩
  have he := (h hd (n - H - 1) (by omega) (by omega)).2
  rw [show n - (n - H - 1) - 1 = H by omega] at he
  exact he

theorem square_root_ninths_of_profile (hc : NinthsProfile) {s : ℝ}
    (hl : 4 / 9 ≤ s) (hu : s ≤ 11 / 24) :
    SquareRootBound s (fun n => 210 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 210 ∣ n) :=
  square_root_ninths_of_counts (by decide) hl hu (ninths_real_of_profile hc hl hu)

end Erdos361.Reciprocal
