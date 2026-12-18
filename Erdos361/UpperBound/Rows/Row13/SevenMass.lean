module

public import Erdos361.UpperBound.Rows.Row13.SmallOrders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Combining the early charges and late widths at order seven -/

@[expose] public section

open scoped BigOperators

namespace Erdos361

/-- An upper bound on a late width that does not charge its minimum. -/
private theorem late_width_le {s z c w : ℝ} (hc : c ≤ s)
    (hw : w ≤ max 0 (s - max z c)) : w ≤ s - c :=
  hw.trans (max_le (by linarith) (by linarith [le_max_right z c]))

/-- A positive late width pays its entire minimum. -/
private theorem late_width_le_of_pos {s z c w : ℝ} (hpos : 0 < w)
    (hw : w ≤ max 0 (s - max z c)) : w ≤ s - z := by
  have h : 0 < s - max z c := by
    by_contra! h
    rw [max_eq_left h] at hw
    linarith
  rw [max_eq_right h.le] at hw
  linarith [le_max_left z c]

/-- When both late labels can occur together only above the complementary budget, their
combined width is at most three quarters of the cutoff. -/
private theorem orderSeven_late_pair {s ℓ L₁ L₂ z₁ z₂ c₁ c₂ : ℝ} (hs0 : 1 / 3 ≤ s)
    (hs1 : s ≤ 2 / 5) (hℓ : 17 * s / 12 ≤ ℓ) (hc₁ : 1 / 6 ≤ c₁) (hc₂ : 1 / 6 ≤ c₂)
    (hL₁ : L₁ ≤ max 0 (s - max z₁ c₁)) (hL₂ : L₂ ≤ max 0 (s - max z₂ c₂))
    (hpair : 0 < L₁ → 0 < L₂ → ℓ ≤ z₁ + z₂) : L₁ + L₂ ≤ 3 * s / 4 := by
  have hL₁' : L₁ ≤ s - 1 / 6 :=
    hL₁.trans (max_le (by linarith) (by linarith [le_max_right z₁ c₁]))
  have hL₂' : L₂ ≤ s - 1 / 6 :=
    hL₂.trans (max_le (by linarith) (by linarith [le_max_right z₂ c₂]))
  rcases le_or_gt L₁ 0 with h₁ | h₁
  · linarith
  rcases le_or_gt L₂ 0 with h₂ | h₂
  · linarith
  · linarith [late_width_le_of_pos h₁ hL₁, late_width_le_of_pos h₂ hL₂, hpair h₁ h₂]

/-- The four order-seven support cases satisfy the quarter bound once the reflected
zero-class charges and the late widths are in place. -/
theorem row13_orderSeven_mass (k : Fin 4) {s ℓ p Z : ℝ} (μ L z : Fin 3 → ℝ)
    (hs0 : 1 / 3 ≤ s) (hs1 : s ≤ 2 / 5) (hℓ : 17 * s / 12 ≤ ℓ) (hZ₀ : 0 ≤ Z) (hZ₁ : Z ≤ s)
    (hcount : 7 * p ≤ s - Z + ∑ i, (μ i + L i))
    (hcharge : ∀ i, ((row13_sevenLabels k i).2.1 : ℝ) * μ i ≤ Z)
    (hlate : ∀ i, L i ≤ max 0 (s - max (z i) (1 / (row13_sevenLabels k i).2.1)))
    (hpair₁ : k = 1 → 0 < L 0 → 0 < L 2 → ℓ ≤ z 0 + z 2)
    (hpair₃ : k = 3 → 0 < L 1 → 0 < L 2 → ℓ ≤ z 1 + z 2) : p ≤ s / 4 := by
  have hzero {q w : ℝ} (hw : w ≤ max 0 (s - max q (1 / 2))) : w ≤ 0 :=
    hw.trans (max_le le_rfl (by linarith [le_max_right q (1 / 2 : ℝ)]))
  rw [Fin.sum_univ_three] at hcount
  have hμ₀ := hcharge 0
  have hμ₁ := hcharge 1
  have hμ₂ := hcharge 2
  have hL₀ := hlate 0
  have hL₁ := hlate 1
  have hL₂ := hlate 2
  fin_cases k
  · change (6 : ℝ) * μ 0 ≤ Z at hμ₀
    change (3 : ℝ) * μ 1 ≤ Z at hμ₁
    change (2 : ℝ) * μ 2 ≤ Z at hμ₂
    change L 0 ≤ max 0 (s - max (z 0) (1 / 6)) at hL₀
    change L 1 ≤ max 0 (s - max (z 1) (1 / 3)) at hL₁
    change L 2 ≤ max 0 (s - max (z 2) (1 / 2)) at hL₂
    linarith [late_width_le (by linarith : (1 : ℝ) / 6 ≤ s) hL₀,
      late_width_le hs0 hL₁, hzero hL₂]
  · change (6 : ℝ) * μ 0 ≤ Z at hμ₀
    change (2 : ℝ) * μ 1 ≤ Z at hμ₁
    change (5 : ℝ) * μ 2 ≤ Z at hμ₂
    change L 0 ≤ max 0 (s - max (z 0) (1 / 6)) at hL₀
    change L 1 ≤ max 0 (s - max (z 1) (1 / 2)) at hL₁
    change L 2 ≤ max 0 (s - max (z 2) (1 / 5)) at hL₂
    linarith [orderSeven_late_pair hs0 hs1 hℓ le_rfl (by norm_num) hL₀ hL₂ (hpair₁ rfl), hzero hL₁]
  · change (3 : ℝ) * μ 0 ≤ Z at hμ₀
    change (2 : ℝ) * μ 1 ≤ Z at hμ₁
    change (4 : ℝ) * μ 2 ≤ Z at hμ₂
    change L 0 ≤ max 0 (s - max (z 0) (1 / 3)) at hL₀
    change L 1 ≤ max 0 (s - max (z 1) (1 / 2)) at hL₁
    change L 2 ≤ max 0 (s - max (z 2) (1 / 4)) at hL₂
    linarith [late_width_le hs0 hL₀, hzero hL₁,
      late_width_le (by linarith : (1 : ℝ) / 4 ≤ s) hL₂]
  · change (2 : ℝ) * μ 0 ≤ Z at hμ₀
    change (5 : ℝ) * μ 1 ≤ Z at hμ₁
    change (4 : ℝ) * μ 2 ≤ Z at hμ₂
    change L 0 ≤ max 0 (s - max (z 0) (1 / 2)) at hL₀
    change L 1 ≤ max 0 (s - max (z 1) (1 / 5)) at hL₁
    change L 2 ≤ max 0 (s - max (z 2) (1 / 4)) at hL₂
    linarith [hzero hL₀,
      orderSeven_late_pair hs0 hs1 hℓ (by norm_num) (by norm_num) hL₁ hL₂ (hpair₃ rfl)]

end Erdos361
