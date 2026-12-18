module

public import Erdos361.Exact.FinalSwitchFloors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded corrections on the last ramp modulo eleven -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem final_eleven_four_error {n M : ℕ} (hd : 420 ∣ n) (hM : 4 * n ≤ 10 * M) :
    let R := finalRampCount 11 4 M n
    11 * R + n ≤ 5 * M ∧ 5 * M ≤ 11 * R + n + 50 := by
  norm_num [finalRampCount, Finset.sum_range_succ]
  omega

private theorem final_eleven_five_error {n M : ℕ} (hd : 420 ∣ n) (hM : 5 * n ≤ 10 * M) :
    let R := finalRampCount 11 5 M n
    22 * R + 3 * n ≤ 12 * M ∧ 12 * M ≤ 22 * R + 3 * n + 120 := by
  have h := final_eleven_four_error (M := M) hd (by omega)
  have he : finalRampCount 11 5 M n = finalRampCount 11 4 M n + (M - 5 * (n / 10)) / 11 := by
    unfold finalRampCount
    rw [Finset.sum_range_succ]
  rw [he]
  omega

/-- The five strict progressions lose at most 50 in their numerators.
The six reflected progressions lose at most 60. -/
theorem final_eleven_approx {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    {n : ℕ} (hd : 420 ∣ n) (hn : 1000 ≤ n) :
    |((finalRampCount 11 4 ⌊s * n⌋₊ n + 3 : ℕ) : ℝ) - (5 * s - 1) / 11 * n| ≤ 10 ∧
      |((finalRampCount 11 5 ⌊(1 - s) * n⌋₊ n + 3 : ℕ) : ℝ) -
        (6 * (1 - s) - 3 / 2) / 11 * n| ≤ 10 := by
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  constructor
  · let M := ⌊s * n⌋₊
    let R := finalRampCount 11 4 M n
    have hf : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
    have ht : s * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM : 4 * n ≤ 10 * M := by
      have := mul_lt_mul_of_pos_right hl hp
      exact_mod_cast (show 4 * (n : ℝ) ≤ 10 * M by linarith only [this, ht, hn'])
    have h' : 11 * (R : ℝ) + n ≤ 5 * M ∧ 5 * (M : ℝ) ≤ 11 * R + n + 50 := by
      exact_mod_cast final_eleven_four_error hd hM
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [ht, h'.2], by linarith only [hf, h'.1]⟩
  · let M := ⌊(1 - s) * n⌋₊
    let R := finalRampCount 11 5 M n
    have hf : (M : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
    have ht : (1 - s) * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM : 5 * n ≤ 10 * M := by
      have := mul_lt_mul_of_pos_right hu hp
      exact_mod_cast (show 5 * (n : ℝ) ≤ 10 * M by linarith only [this, ht, hn'])
    have h' : 22 * (R : ℝ) + 3 * n ≤ 12 * M ∧ 12 * (M : ℝ) ≤ 22 * R + 3 * n + 120 := by
      exact_mod_cast final_eleven_five_error hd hM
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [ht, h'.2], by linarith only [hf, h'.1]⟩

end Erdos361.Reciprocal
