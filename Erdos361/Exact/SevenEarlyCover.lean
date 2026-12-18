module

public import Erdos361.Exact.SevenEarlyTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Choosing two windows below eight twenty-sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Use up to four periods when the budgets allow them. Otherwise
round up the second budget with a half-period allowance for parity. -/
private theorem seven_early_choice {s a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 2 ≤ k ∧
      ((k / 2 : ℕ) : ℝ) * a ≤ (k : ℝ) * a / 2 ∧
      4 * s - 1 ≤ (k : ℝ) * a + ((k / 2 : ℕ) : ℝ) * a ∧
      4 * s - 1 ≤ (k : ℝ) * a + ((k / 2 : ℕ) : ℝ) * a / 2 + 3 * a / 4 ∧
      ((k : ℝ) * a = 2 * a ∨
        ((k : ℝ) * a ≤ 4 * s - 1 ∧
          ((k : ℝ) * a ≤ 4 * a ∨ 11 * ((k : ℝ) * a) ≤ 10 * (4 * s - 1)))) := by
  by_cases h₂ : 4 * s - 1 ≤ 3 * a
  · refine ⟨2, by decide, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num <;> linarith
  by_cases h₃ : 4 * s - 1 ≤ 4 * a
  · refine ⟨3, by decide, ?_, ?_, ?_, Or.inr ⟨?_, Or.inl ?_⟩⟩ <;> norm_num <;> linarith
  by_cases h₄ : 4 * s - 1 ≤ 23 * a / 4
  · refine ⟨4, by decide, ?_, ?_, ?_, Or.inr ⟨?_, Or.inl ?_⟩⟩ <;> norm_num <;> linarith
  let Y := (4 * (4 * s - 1) - 2 * a) / 5
  let k := ⌈Y / a⌉₊
  have hY : 0 < Y := by unfold Y; linarith
  have hlo : Y ≤ (k : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil (Y / a))
  have hhi : ((k : ℝ) - 1) * a < Y := (lt_div_iff₀ ha).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity : 0 ≤ Y / a)))
  unfold Y at hlo hhi
  have hk : 3 < k := by
    have h : (3 : ℝ) < k := lt_of_mul_lt_mul_right (by linarith) ha.le
    exact_mod_cast h
  have hp : (2 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k / 2 by omega)
  have hp₀ : 2 * ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  have hp₁ : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
  have hu := mul_le_mul_of_nonneg_right hp ha.le
  have hu₀ := mul_le_mul_of_nonneg_right hp₀ ha.le
  have hu₁ := mul_le_mul_of_nonneg_right hp₁ ha.le
  refine ⟨k, by omega, by linarith, by linarith, by linarith, Or.inr ?_⟩
  exact ⟨by linarith, Or.inr (by linarith)⟩

/-- On this strip the growth comparison holds for every nonnegative
arity. The coefficient of the prefix length changes sign at seven. -/
private theorem seven_early_growth {y z : ℝ} (hl : 1 / 11 ≤ y) (hu : y ≤ 7 / 50)
    (hz : y / 4 - 3 / 200 ≤ z) (h : ℕ) :
    h * y - h * (h + 1 : ℝ) * z / 2 < 1 / 2 := by
  have hc := mul_le_mul_of_nonneg_left hz (show 0 ≤ (h : ℝ) * (h + 1) by positivity)
  rcases le_total (h : ℝ) 7 with hh | hh
  · have hb := mul_le_mul_of_nonneg_left hu
      (mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr hh))
    nlinarith only [hc, hb, sq_nonneg (2 * (h : ℝ) - 13)]
  · have hb := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr hh))
    nlinarith only [hc, hb, sq_nonneg (34 * (h : ℝ) - 383)]

/-- The chosen windows leave a prefix in the earlier ramp, or one
that passes the site test or a growth test. -/
theorem seven_early_cover {s a : ℝ} (hl : 31 / 120 < s) (hu : s < 8 / 27)
    (ha : 0 < a) (hb : a ≤ 101 / 1000) (hd : a < 99 / 1000 ∨ 5 / 18 ≤ s) :
    ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) * a ≤ s ∧
      4 * s - 1 ≤ (k : ℝ) * a + ((k / 2 : ℕ) : ℝ) * a ∧
      ((1 / 6 ≤ s - k * a ∧ s - k * a ≤ 37 / 150) ∨
        (4 * s - 1 ≤ (k : ℝ) * a + ((k / 2 : ℕ) : ℝ) * a / 2 + 3 * a / 4 ∧
         (27 / 100 ≤ s ∨ 1 / 25 ≤ a) ∧
         SevenEarlyTests s a (s - k * a) ((2 * s - 1 / 6) / 7 - 151 / 600 * (k * a)))) := by
  obtain ⟨k, hk, hp, h₁, h₂, ht⟩ := seven_early_choice (s := s) ha
  have hts : (k : ℝ) * a ≤ s := by rcases ht with h | h <;> linarith
  refine ⟨k, hk, hts, h₁, ?_⟩
  let y := s - k * a
  let z := (2 * s - 1 / 6) / 7 - 151 / 600 * (k * a)
  rcases le_or_gt (1 / 6) y with hy | hy
  · exact Or.inl ⟨hy, by linarith⟩
  have hscale : 27 / 100 ≤ s ∨ 1 / 25 ≤ a := by
    unfold y at hy
    rcases ht with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine Or.inr ⟨h₂, hscale, ?_⟩
  have hz : 0 < z := by
    unfold z
    rcases ht with h | h
    · rcases hd with h' | h' <;> linarith
    · linarith
  by_cases hsite : y - a < z
  · exact Or.inl ⟨hz, hsite⟩
  by_cases hseven : y < 7 * z
  · exact Or.inr (Or.inl ⟨hy.le, hseven⟩)
  have hpack : y - a < 7 * z := by
    unfold y z
    rcases ht with h | ⟨h, h' | h'⟩ <;> linarith
  have hlo : 1 / 11 ≤ y := by
    unfold y z at hsite
    unfold y
    rcases ht with h | h <;> linarith
  have hhi : y ≤ 7 / 50 := by
    unfold y z at hseven
    unfold y
    linarith
  have hcharge : y / 4 - 3 / 200 ≤ z := by
    unfold y z
    linarith
  exact Or.inr (Or.inr (Or.inr ⟨by linarith, hz,
    fun h _ _ => seven_early_growth hlo hhi hcharge h, Or.inl hpack⟩))

end Erdos361.Reciprocal
