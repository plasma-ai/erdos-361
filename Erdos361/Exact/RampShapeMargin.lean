module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # The margins of the first prime ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A fixed interior ratio leaves room for the exceptional terms at
the bottom of the second progression. -/
theorem ramp_five_margin {M : ℕ → ℕ} {c : ℝ} (h₁ : 1 / 4 < c) (h₂ : c < 1 / 3)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, n / 4 + 20 ≤ M n ∧ 3 * M n < n := by
  have h := hlim.sub (tendsto_const_div_atTop_nhds_zero_nat (20 : ℝ))
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds h₁), hlim.eventually (gt_mem_nhds h₂),
    eventually_gt_atTop 0] with n hl hu hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  have hlow : n + 80 ≤ 4 * M n := by
    exact_mod_cast (show (n : ℝ) + 80 ≤ 4 * M n by linarith)
  exact ⟨by omega, by exact_mod_cast (show 3 * (M n : ℝ) < n by linarith)⟩

end Erdos361.Reciprocal
