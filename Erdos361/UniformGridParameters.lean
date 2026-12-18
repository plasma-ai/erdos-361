module

public import Erdos361.ArcGrid
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- Choose the trimming cutoff, cell-density threshold and first-coordinate
partition from the error budget before choosing the target integer. -/
theorem exists_uniform_grid_parameters {c : ℚ} {δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ (a : ℚ) (θ : ℝ) (D l r : ℕ), 0 < a ∧ a < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      (a : ℝ) + θ < δ ∧ 2 ∣ D ∧ ⌊1 / a⌋₊ < D ∧ (l : ℚ) = a * D ∧ (r : ℚ) = c * D := by
  have halfpos : 0 < δ / 2 := half_pos hδ
  obtain ⟨a, ha, hsmall⟩ := exists_pos_rat_lt (lt_min (Rat.cast_pos.mpr hc) halfpos)
  have hac : a < c := Rat.cast_lt.mp (lt_min_iff.mp hsmall).1
  have habudget : (a : ℝ) < δ / 2 := (lt_min_iff.mp hsmall).2
  let θ : ℝ := min 1 (δ / 2)
  have hθ : 0 < θ := lt_min zero_lt_one halfpos
  have hsum : (a : ℝ) + θ < δ := by
    have : θ ≤ δ / 2 := min_le_right _ _
    linarith
  obtain ⟨D, l, r, hfine, heven, hl, hr⟩ := exists_arc_grid ha.le hc.le ⌊1 / a⌋₊
  exact ⟨a, θ, D, l, r, ha, hac, hθ, min_le_left _ _, hsum, heven, by omega, hl, hr⟩

end Erdos361
