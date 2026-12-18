module

public import Erdos361.UpperBound.Rows.Row10.ShortGates
import all Erdos361.UpperBound.Rows.Row10.ShortGates
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Short conductor bounds at equality in the order-five comparison

Below nine twenty-seconds the cutoff is strictly less than twelve
times the threshold mass. This leaves the same range of Lev parameters
when the mass equals the threshold.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row10

/-- The conductor lies below the target even if the step divides six. -/
theorem order_five_short_lt_one {c m b : ℝ} {d k : ℕ}
    (hcl : 3 / 8 < c) (hch : c < 9 / 22) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hm : shortMass c ≤ m) (hb : b ≤ shortCutoff c)
    (hspan : d * k * m ≤ b) (hspan' : b ≤ d * (k + 1) * m) :
    k * (2 * b - (k + 1) * d * m) < 1 ∧ d * k < 12 := by
  obtain ⟨hA, hp⟩ := short_later hcl.le
  have hm0 : 0 < m := by linarith
  have hdk : d * k < 12 := by
    have h : (d : ℝ) * k < 12 := lt_of_mul_lt_mul_right (by linarith) hm0.le
    exact_mod_cast h
  refine ⟨?_, hdk⟩
  have hk12 : k < 12 := (Nat.le_mul_of_pos_left k hd).trans_lt hdk
  rcases le_or_gt k 7 with hk7 | hk7
  · have hkc : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
    have hleft := mul_le_mul_of_nonneg_left
      (show 2 * b - (k + 1) * d * m ≤ 1 / 8 by linarith) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  · have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdm := hm.trans (le_mul_of_one_le_left hm0.le hd0)
    rw [hA] at hb
    rw [hp] at hdm
    interval_cases k <;> norm_num <;> linarith only [hch, hb, hdm]

/-- Each nondividing step has a conductor low enough for the residue bounds. -/
theorem order_five_short_le_ceiling {c m b : ℝ} {d k : ℕ}
    (hcl : 3 / 8 < c) (hch : c < 9 / 22) (hd : 1 ≤ d) (hk : 1 ≤ k) (hd6 : ¬ d ∣ 6)
    (hm : shortMass c ≤ m) (hb : b ≤ shortCutoff c)
    (hspan : d * k * m ≤ b) (hspan' : b ≤ d * (k + 1) * m) :
    k * (2 * b - (k + 1) * d * m) ≤ shortCeiling c d ∧
      shortCeiling c d ≤ c ∧ 2 * c + shortCeiling c d ≤ 1 := by
  obtain ⟨hA, hp⟩ := short_later hcl.le
  have hdk := (order_five_short_lt_one hcl hch hd hk hm hb hspan hspan').2
  have hd4 : 4 ≤ d := by
    by_contra! hd'
    exact hd6 (by interval_cases d <;> decide)
  have hd12 : d < 12 := (Nat.le_mul_of_pos_right d hk).trans_lt hdk
  have hbound := mul_le_mul_of_nonneg_left
    (show 2 * b - (k + 1) * d * m ≤ shortCutoff c by linarith) (Nat.cast_nonneg (α := ℝ) k)
  by_cases he : d = 4
  · subst d
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    change _ ≤ 2 * shortCutoff c ∧ 2 * shortCutoff c ≤ c ∧ 2 * c + 2 * shortCutoff c ≤ 1
    exact ⟨hbound.trans (mul_le_mul_of_nonneg_right hk2 (by linarith)), by linarith, by linarith⟩
  by_cases he' : d = 5
  · subst d
    have hk2 : k ≤ 2 := by omega
    change _ ≤ 3 / 22 ∧ 3 / 22 ≤ c ∧ 2 * c + 3 / 22 ≤ 1
    refine ⟨?_, by linarith, by linarith⟩
    interval_cases k
    · norm_num at hbound ⊢
      linarith
    · norm_num
      linarith
  have hd7 : 7 ≤ d := by
    by_contra! hd'
    obtain rfl : d = 6 := by omega
    exact hd6 dvd_rfl
  obtain rfl : k = 1 := by
    by_contra hne
    have := Nat.mul_le_mul hd7 (show 2 ≤ k by omega)
    omega
  simp [shortCeiling, he, he']
  have hdR : (7 : ℝ) ≤ d := by exact_mod_cast hd7
  refine ⟨?_, by linarith, by linarith⟩
  rw [hA] at hb
  rw [hp] at hm
  interval_cases d <;> norm_num <;> linarith only [hch, hb, hm]

end Erdos361.Reciprocal
