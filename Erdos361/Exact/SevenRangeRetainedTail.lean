module

public import Erdos361.UpperBound.Rows.Row16.FloorRetainedConductor
import Mathlib.Tactic.Linarith

/-! # Conductor heights in the order-seven retained prefix -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row16

/-- On the retained interval the affine lower bound on the prefix mass
exceeds both allowances, even at the two endpoints. -/
private theorem seven_range_retained_gap {A s : ℝ} (ha : 19 / 275 ≤ A) (hb : A ≤ 1 / 5)
    (hA : 1 - 3 * s ≤ A) :
    max (g15PrefixCap A) (A / 16) < A / 4 - 1 / 42 + s / 28 := by
  have h₀ : 0 ≤ A := by linarith
  have hden : 1 + 19 / 20 * A ≤ 1 + A - A ^ 2 / 4 := by
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr hb)]
  have hline : 0 ≤ 5 / 21 * A - 1 / 84 := by linarith
  have hpoly : A ^ 2 < (5 / 21 * A - 1 / 84) * (1 + 19 / 20 * A) := by
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  apply max_lt _ (by linarith)
  refine lt_of_lt_of_le (b := 5 / 21 * A - 1 / 84) ?_ (by linarith)
  exact (div_lt_iff₀ (by linarith : 0 < 1 + A - A ^ 2 / 4)).mpr
    (hpoly.trans_le (mul_le_mul_of_nonneg_left hden hline))

/-- A competitive retained prefix forces one of six conductor orders. -/
theorem seven_range_retained_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s A : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (hA₁ : 1 - 3 * s ≤ A)
    (hA₂ : A ≤ 1 - 3 * s + 17 / 200) (hex : (2 * s - 1 / 6) / 7 ≤ P A + (s - A) / 4) :
    ∃ d, (d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 14) ∧
      LabelTail U S d 0 (floorRetainedHeight d) := by
  have hA : 19 / 275 ≤ A := by linarith
  have hA' : A ≤ 1 / 5 := by linarith
  apply floor_retained_conductor hP hd (by linarith) hA'
  exact (seven_range_retained_gap hA hA' hA₁).trans_le (by linarith)

end Erdos361.Reciprocal
