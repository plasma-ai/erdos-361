module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace Erdos361

/-- Choose separate budgets for deleted edges and for small intersections of
parts with one of the `k` layers. -/
theorem cycle_budget_parameters {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∃ e t : ℝ, 0 < e ∧ 0 < t ∧ e ≤ 1 / 2 ∧ t ≤ 1 / 2 ∧
      e * (k : ℝ)^2 + 2 * t * k ≤ η := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let e := min (1 / 2 : ℝ) (η / (4 * k ^ 2))
  let t := min (1 / 2 : ℝ) (η / (8 * k))
  refine ⟨e, t, lt_min (by norm_num) (by positivity), lt_min (by norm_num) (by positivity),
    min_le_left .., min_le_left .., ?_⟩
  have he : e * (4 * k ^ 2) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have ht : t * (8 * k) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  linarith

end Erdos361
