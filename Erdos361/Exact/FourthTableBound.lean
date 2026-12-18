module

public import Erdos361.Exact.FourthTableDefs
public import Erdos361.Exact.SquareRootBound
import all Erdos361.Exact.SquareRootFourth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The square-root correction for the fourth-band table

The prime rows have three floors at either rounding of the cutoff.
At the common endpoint of the plateau and the interval, the lower
count uses the triangular budget and the upper count uses the plateau.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem fourth_prime_approx {p n N : ℕ} {s l b : ℝ}
    (hd : FourthClass p l b n) (hl : l < s) (hu : s < b)
    (hN : |(N : ℝ) - s * n| ≤ 2) :
    |(finalRampCount p 2 N n : ℝ) - (3 * s - 3 / ((p : ℝ) - 1)) / p * n| ≤ 4 := by
  have h420 := hd.1
  have hp : p = 11 ∨ p = 13 := by
    rcases hd.2 with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · linarith [h.2.1, h.2.2.1]
  have hs : 1 / 5 < s := by
    rcases hd.2 with h | h | h <;> linarith [h.2.1]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hN
  have hM : n ≤ 5 * (N + 2) := by
    exact_mod_cast (show (n : ℝ) ≤ 5 * (N + 2 : ℝ) by
      linarith [mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg (α := ℝ) n)])
  let W := n / (p - 1)
  let R := finalRampCount p 2 N n
  have hw : ((p : ℝ) - 1) * W = n := by
    rcases hp with rfl | rfl
    · norm_num [W]
      exact_mod_cast (show 10 * (n / 10) = n by omega)
    · norm_num [W]
      exact_mod_cast (show 12 * (n / 12) = n by omega)
  have hr : 3 * (N : ℝ) ≤ p * (R : ℝ) + 3 * W + 36 ∧
      p * (R : ℝ) + 3 * W ≤ 3 * N + 4 := by
    exact_mod_cast (show 3 * N ≤ p * R + 3 * W + 36 ∧ p * R + 3 * W ≤ 3 * N + 4 by
      rcases hp with rfl | rfl <;>
        norm_num [R, W, finalRampCount, Finset.sum_range_succ] <;> omega)
  rcases hp with rfl | rfl <;> norm_num at hw hr ⊢ <;>
    exact abs_le.mpr ⟨by linarith only [hw, hr.1, hlo], by linarith only [hw, hr.2, hhi]⟩

theorem square_root_fourth_of_real {p : ℕ} {s l b : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (he : ∀ᶠ n in atTop, FourthClass p l b n →
      maximumSizeReal s n = fourthTableLow p s l b ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fourthTableHigh p s l b (n - ⌊(1 - s) * n⌋₊ - 1) n) :
    SquareRootBound s (FourthClass p l b) ∧ SquareRootBound (1 - s) (FourthClass p l b) := by
  let m := (3 * s - 3 / ((p : ℝ) - 1)) / p
  constructor
  · apply square_root_of_rows (by linarith) {1 / 30, m} 9
    filter_upwards [he] with n h
    intro hd
    have h420 := hd.1
    rw [(h hd).1, fourthTableLow]
    split_ifs with hb hs
    · exact Or.inr ⟨by linarith, fourth_count_approx hl hu (by omega)⟩
    · refine Or.inl ⟨1 / 30, by simp, ?_⟩
      have hd' : 30 * ((n / 30 : ℕ) : ℝ) = n := by
        exact_mod_cast (show 30 * (n / 30) = n by omega)
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine Or.inl ⟨m, by simp, ?_⟩
      obtain ⟨hlo, hhi⟩ := abs_le.mp (fourth_prime_approx hd (lt_of_not_ge hs)
        (lt_of_not_ge hb) (Shared.abs_floor_sub_le (by linarith) n))
      rw [Nat.cast_add, Nat.cast_ofNat]
      unfold m
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  · apply square_root_of_linear (by linarith)
    refine ⟨{1 / 2 - s + 1 / 30, 3 / 10, 1 / 2 - s + m}, 9, ?_⟩
    filter_upwards [he, eventually_ge_atTop 8] with n h hn
    intro hd
    have h420 := hd.1
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    have hhalf : N ≤ n / 2 := by
      have h₂ : 2 * N ≤ n := by
        have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
        exact_mod_cast (show 2 * (N : ℝ) ≤ n by
          linarith only [hn', (abs_le.mp hN).2,
            mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)])
      omega
    have h₂ : 2 * ((n / 2 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 2 * (n / 2) = n by omega)
    rw [(h hd).2, fourthTableHigh]
    split_ifs with hs hb
    · refine ⟨1 / 2 - s + 1 / 30, by simp, ?_⟩
      have hd' : 30 * ((n / 30 : ℕ) : ℝ) = n := by
        exact_mod_cast (show 30 * (n / 30) = n by omega)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hhalf, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith only [h₂, hd', (abs_le.mp hN).2],
        by linarith only [h₂, hd', (abs_le.mp hN).1]⟩
    · refine ⟨3 / 10, by simp, ?_⟩
      have hi : 10 * ((n / 2 - n / 5 + 1 : ℕ) : ℝ) = 3 * n + 10 := by
        exact_mod_cast (show 10 * (n / 2 - n / 5 + 1) = 3 * n + 10 by omega)
      exact abs_le.mpr ⟨by linarith only [hi], by linarith only [hi]⟩
    · refine ⟨1 / 2 - s + m, by simp, ?_⟩
      obtain ⟨hlo, hhi⟩ := abs_le.mp (fourth_prime_approx hd (lt_of_not_ge hs)
        (lt_of_not_ge hb) hN)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hhalf, Nat.cast_one]
      unfold m
      exact abs_le.mpr ⟨by linarith only [h₂, hlo, (abs_le.mp hN).2],
        by linarith only [h₂, hhi, (abs_le.mp hN).1]⟩

end Erdos361.Reciprocal
