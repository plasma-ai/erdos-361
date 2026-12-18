module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Erdos361

/-- The uniformity tolerance fits the edge-deletion budget and leaves a
positive main term after replacing all `k` cycle edges by their densities. -/
theorem exists_cycle_uniformity {k : ℕ} (hk : 0 < k) {e t : ℝ}
    (he : 0 < e) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ e / 8 ∧ 0 < (e / 4) ^ k * t ^ k - k * ρ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let F := (e / 4) ^ k * t ^ k
  have hF : 0 < F := by dsimp [F]; positivity
  let ρ := min (e / 8) (F / (2 * k))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have h : ρ * (2 * k) ≤ F := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨ρ, hρ, min_le_left .., ?_⟩
  change 0 < F - k * ρ
  linarith

/-- A single cycle-count threshold covers both small graphs and the lower bound
obtained from regularity parts of size at least `n / (2 * (b + 1))`. -/
theorem exists_cycle_threshold (k l b : ℕ) {F : ℝ} (hF : 0 < F) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ n : ℕ, n ≤ l → δ * (n : ℝ) ^ k ≤ 1) ∧
      ∀ n : ℕ, δ * (n : ℝ) ^ k ≤ F * ((n : ℝ) / (2 * (b + 1))) ^ k := by
  let δ := min ((1 / (l + 1 : ℝ)) ^ k) (F * (1 / (2 * (b + 1) : ℝ)) ^ k)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro n hn
    have hn' : (n : ℝ) ≤ l + 1 := by exact_mod_cast hn.trans (Nat.le_succ l)
    have hratio : (1 / (l + 1 : ℝ)) * n ≤ 1 := by
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr hn'
    calc
      δ * (n : ℝ) ^ k ≤ (1 / (l + 1 : ℝ)) ^ k * n ^ k := by
        exact mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
      _ = ((1 / (l + 1 : ℝ)) * n) ^ k := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) hratio
  · intro n
    calc
      δ * (n : ℝ) ^ k ≤ (F * (1 / (2 * (b + 1) : ℝ)) ^ k) * n ^ k := by
        exact mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
      _ = F * ((n : ℝ) / (2 * (b + 1))) ^ k := by rw [mul_assoc, ← mul_pow, one_div_mul_eq_div]

end Erdos361
