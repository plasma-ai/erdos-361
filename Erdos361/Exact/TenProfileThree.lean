module

public import Erdos361.Exact.TenProfileDefs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three windows in the prefix at 3/10

The short prefix has width below four times its mass. Of the five
possible Lev types only the first survives. The tenfold and elevenfold
intervals then force the two endpoints of the first band.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem ten_lev_three {a p : ℝ} {F : ℝ → Prop} (ha : 19 / 220 < a) (hb : a ≤ 1 / 10)
    (hp : 3 / 55 - a / 2 ≤ p) (h : TenLev a (3 / 10 - 2 * a) p F) :
    a = 1 / 11 ∧ p = 1 / 110 ∧ F (1 / 110) := by
  obtain ⟨d, j, w, hF, hd, hj, hw, hpack, hwidth, hfill⟩ := h
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 4 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ p by linarith)]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 1 ∧ j = 3 ∨
      d = 2 ∧ j = 1 ∨ d = 3 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    have h₁₁ := (hfill 11 (by decide)).1 (by decide) (by decide)
    norm_num at hpack h₁₀ h₁₁
    specialize h₁₀ (by linarith)
    have hlo : 1 ≤ 11 * a + 2 * w - 2 * p := by
      by_contra! h
      linarith [h₁₁ h]
    have heq : w = 1 / 110 := by linarith
    exact ⟨by linarith, by linarith, heq ▸ hF⟩
  · have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]

end Erdos361.Reciprocal
