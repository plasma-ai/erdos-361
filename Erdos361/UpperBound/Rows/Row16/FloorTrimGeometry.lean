module

public import Erdos361.UpperBound.Rows.Row16.G15TrimGeometry
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The floor-rounded cutoff and physical tail budget of Row 16 -/

@[expose] public section

namespace Erdos361.Row16

/-- Number of whole periods up to the budget `4s-1`, rounded down. -/
noncomputable def floorTrimCount (s Y : ℝ) : ℕ := ⌊(4 * s - 1) / Y⌋₊

/-- The tail height loss equals the positive part of the remainder above half
a period, with a second bound from the presence of at least two periods. -/
noncomputable def floorTrimLoss (s Y : ℝ) : ℝ := max 0 (min (Y / 2) (4 * s - 1 - 5 * Y / 2))

/-- Floor rounding retains a positive-scale prefix, and the physical tail
height is controlled using either bound for the fractional remainder. -/
theorem floor_trim_geometry {s Y : ℝ} (hY : 0 < Y) (hD : 2 * Y ≤ 4 * s - 1) :
    let k := floorTrimCount s Y
    let A := s - (k : ℝ) * Y
    let T := 2 * s - ((k : ℝ) - 1) * Y
    2 ≤ k ∧ 1 - 3 * s ≤ A ∧ A ≤ 1 - 3 * s + Y ∧
      2 * T < 1 + Y ∧ T - 3 * Y / 2 ≤ 1 - 2 * s + floorTrimLoss s Y := by
  let D := 4 * s - 1
  let k := floorTrimCount s Y
  let w := (k : ℝ) * Y
  have hQ : (2 : ℝ) ≤ D / Y := (le_div_iff₀ hY).mpr hD
  have hQ₀ : 0 ≤ D / Y := by linarith only [hQ]
  have hk : 2 ≤ k := Nat.le_floor hQ
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hky : 2 * Y ≤ w := mul_le_mul_of_nonneg_right hkR hY.le
  have hlo : w ≤ D := (le_div_iff₀ hY).mp (Nat.floor_le hQ₀)
  have hhi : D < w + Y := by
    have h := (div_lt_iff₀ hY).mp (Nat.lt_floor_add_one (D / Y))
    simpa only [add_mul, one_mul, D, w, k, floorTrimCount] using h
  change 2 ≤ k ∧ 1 - 3 * s ≤ s - w ∧ s - w ≤ 1 - 3 * s + Y ∧
    2 * (2 * s - ((k : ℝ) - 1) * Y) < 1 + Y ∧
      2 * s - ((k : ℝ) - 1) * Y - 3 * Y / 2 ≤ 1 - 2 * s + floorTrimLoss s Y
  have hT : 2 * s - ((k : ℝ) - 1) * Y = 2 * s - w + Y := by dsimp only [w]; ring
  rw [hT]
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · dsimp only [D] at hlo
    linarith only [hlo]
  · dsimp only [D] at hhi
    linarith only [hhi]
  · dsimp only [D] at hhi
    linarith only [hhi, hky]
  · have h₁ : D - w - Y / 2 ≤ Y / 2 := by linarith only [hhi]
    have h₂ : D - w - Y / 2 ≤ D - 5 * Y / 2 := by linarith only [hky]
    have h := (le_min h₁ h₂).trans (le_max_right 0 _)
    change D - w - Y / 2 ≤ floorTrimLoss s Y at h
    dsimp only [D] at h
    linarith only [h]

/-- The floor tail height depends continuously on the actual normalized period. -/
theorem continuous_floorTrimLoss (s : ℝ) : Continuous (floorTrimLoss s) := by
  unfold floorTrimLoss
  fun_prop

end Erdos361.Row16
