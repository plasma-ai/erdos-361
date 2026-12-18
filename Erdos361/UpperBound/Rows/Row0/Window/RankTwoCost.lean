module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Cost of paired tails above three quarters of the arity -/

@[expose] public section

namespace Erdos361.Row0

private theorem scalar_slack {j h : ℝ} (hd : j + 2 ≤ h) (hfit : 3 * h < 4 * j) :
    3000 * j < 2300 * h + 33 * j * (2 * j + 1 - h) := by
  let d := h - j - 2
  let w := j - 3 * d
  have hd₀ : 0 ≤ d := by unfold d; linarith
  have hw : 0 < w := by unfold w d; linarith
  have hslack : 0 < 33 * w ^ 2 - 733 * w + 4600 := by
    nlinarith only [sq_nonneg (66 * w - 733)]
  have hh : 0 < 33 * w ^ 2 - 733 * w + 4600 + 165 * w * d + 198 * d ^ 2 + 101 * d := by
    nlinarith only [hslack, mul_nonneg hw.le hd₀, sq_nonneg d, hd₀]
  unfold w d at hh
  nlinarith only [hh]

/-- Both the paired-run length and the cost fit uniformly, including order 24. -/
theorem rank_two_cost {e j h : ℕ} {Y t z : ℝ} (he : 8 ≤ e) (hj : j = e / 2 - 1)
    (hs : e < 2 * h) (hrank : h + 2 ≤ e) (hfit : 3 * h < 4 * j)
    (hY : 11 / 1000 ≤ Y) (hb : h * t ≤ 1 + Y) (hz : Y / h < z) :
    Y < 2 * ((j / 2 : ℕ) : ℝ) * (Y - 2 * (2 * Y - e * z)) ∧
    (j : ℝ) * (t - Y + (2 * Y - e * z)) < 23 / 30 := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have e₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have j₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hY₀ : 0 < Y := by linarith
  have hsur := mul_lt_mul_of_pos_left ((div_lt_iff₀ h₀).mp hz) e₀
  constructor
  · have h₁ : 3 * (h : ℝ) + 4 ≤ 2 * e := by exact_mod_cast (show 3 * h + 4 ≤ 2 * e by omega)
    have h₂ : (h : ℝ) ≤ 4 * (2 * ((j / 2 : ℕ) : ℝ)) := by
      exact_mod_cast (show h ≤ 4 * (2 * (j / 2)) by omega)
    have hgap : 4 * Y < (h : ℝ) * (Y - 2 * (2 * Y - e * z)) := by
      nlinarith only [hsur, mul_le_mul_of_nonneg_right h₁ hY₀.le]
    have hpos : 0 < Y - 2 * (2 * Y - e * z) :=
      pos_of_mul_pos_right (lt_trans (by positivity) hgap) h₀.le
    nlinarith only [hgap, mul_le_mul_of_nonneg_right h₂ hpos.le]
  · have h₁ : 2 * (j : ℝ) + 2 ≤ e := by exact_mod_cast (show 2 * j + 2 ≤ e by omega)
    have h₂ : (h : ℝ) + 2 ≤ e := by exact_mod_cast hrank
    have hslack := scalar_slack (j := j) (h := h)
      (by exact_mod_cast (show j + 2 ≤ h by omega)) (by exact_mod_cast hfit)
    have hcost : (h : ℝ) * (t - Y + (2 * Y - e * z)) < 1 - (2 * j + 1 - h) * (11 / 1000) := by
      nlinarith only [hsur, hb, h₁,
        mul_le_mul_of_nonneg_left hY (show 0 ≤ (e : ℝ) - h - 1 by linarith)]
    apply lt_of_mul_lt_mul_left _ h₀.le
    nlinarith only [hslack, mul_lt_mul_of_pos_left hcost j₀]

end Erdos361.Row0
