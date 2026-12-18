module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Compatible sums of the shorter prefix on the two-sevenths plateau -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Only step and parameter one survive. The tenfold sum ends at or
below the target while the elevenfold sum begins at or above it. -/
theorem two_band_large_arithmetic {d j : ℕ} {a p w : ℝ}
    (ha : 151 / 2310 ≤ a) (hb : a < 3 / 28) (hp : 3 / 56 - a / 2 ≤ p)
    (hd : 0 < d) (hj : 0 < j) (hw : w ≤ 921 / 3080 - 3 * a)
    (hpack : (d : ℝ) * j * p ≤ w) (hwidth : w ≤ (d : ℝ) * (j + 1) * p)
    (hfill : ∀ k : ℕ, 2 * j ≤ k → d ∣ k → d ∣ 420 →
      (k : ℝ) * a + 2 * (j : ℝ) * w - (j : ℝ) * (j + 1) * d * p < 1 →
      (k : ℝ) * a + (k - 2 * (j : ℝ)) * w + (j : ℝ) * (j + 1) * d * p ≤ 1) :
    d = 1 ∧ j = 1 ∧ 33 / 364 ≤ a ∧ a ≤ 13 / 140 ∧ 10 * a + 8 * w + 2 * p ≤ 1 := by
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have h₅ : (5 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ p by linarith)]
  have hd₄ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₄ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    have h₁₁ := hfill 11 (by decide) (by decide) (by decide)
    have h₁₂ := hfill 12 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀ h₁₁ h₁₂
    specialize h₁₀ (by linarith)
    have hlo : 1 ≤ 11 * a + 2 * w - 2 * p := by
      by_contra! h
      specialize h₁₁ h
      linarith [h₁₂ (by linarith)]
    exact ⟨rfl, rfl, by linarith, by linarith, by linarith⟩
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := hfill 9 (by decide) (by decide) (by decide)
    have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₉ h₁₀
    specialize h₉ (by linarith)
    linarith [h₁₀ (by linarith)]
  · have h₉ := hfill 9 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₁₀ := hfill 10 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := hfill 9 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₈ := hfill 8 (by decide) (by decide) (by decide)
    norm_num at hpack hwidth h₈
    linarith [h₈ (by linarith)]

end Erdos361.Reciprocal
