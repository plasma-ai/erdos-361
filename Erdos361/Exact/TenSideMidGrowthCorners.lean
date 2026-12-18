module

public import Erdos361.Exact.TenSideMidData
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict fixed-order bounds on the order-thirteen ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

private def growthCoeff (e j : ℕ) : ℚ :=
  1 / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℚ) / e) - 1 / e)) - 4 * ((j : ℚ) / e)

private theorem growth_corners :
    ∀ e j : Fin 25, ¬ e.val ∣ 4620 → 1 ≤ j.val → j.val ≤ e.val →
      ¬ ((e.val = 8 ∨ e.val = 9 ∨ e.val = 13) ∧ j.val = 2) →
      let x := (j.val : ℚ) / e.val - 4 / 13
      let y := growthCoeff e.val j.val
      x * (133 / 440) + y * (91 / 1650) ≤ -77 / 2000 ∧
      x * (133 / 440) + y * (63 / 1000) ≤ -77 / 2000 ∧
      x * (11 / 36) + y * (91 / 1650) ≤ -77 / 2000 ∧
      x * (11 / 36) + y * (63 / 1000) ≤ -77 / 2000 := by
  decide +kernel

/-- Maximize over the support density for orders at least 25. At lower
orders the four corners give strict bounds except at three ranks. -/
theorem ten_side_mid_growth_lt {s a : ℝ} {e j : ℕ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 91 / 1650 ≤ a) (ha₁ : a ≤ 63 / 1000) (hD : ¬ e ∣ 4620)
    (hj₀ : 1 ≤ j) (hj₁ : j ≤ e) (hex : ¬ ((e = 8 ∨ e = 9 ∨ e = 13) ∧ j = 2)) :
    a / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℝ) / e) - 1 / e)) * a +
      ((j : ℝ) / e) * (s - 4 * a) < (4 * s - 1 / 2) / 13 := by
  set ρ : ℝ := j / (e : ℝ)
  set η : ℝ := 1 / (e : ℝ)
  have hW : 0 ≤ s - 4 * a := by linarith
  rcases le_or_gt 25 e with he₂₅ | he₂₅
  · have hη : η ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he₂₅)
    set θ : ℝ := 1 / 8 + η / 2 with hθ
    have hlarge : 3 * a / 4 + θ * (s - 4 * a) < (4 * s - 1 / 2) / 13 := by
      have hmul := mul_le_mul_of_nonneg_right (show θ ≤ 29 / 200 by rw [hθ]; linarith) hW
      linarith
    rcases le_total ρ θ with h | h
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_left (1 / 4 : ℝ) (1 / 2 - (2 * ρ - η))) (by linarith : 0 ≤ a)
      have hmul := mul_le_mul_of_nonneg_right h hW
      linarith
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 4 : ℝ) (1 / 2 - (2 * ρ - η))) (by linarith : 0 ≤ a)
      have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * a - (s - 4 * a) by linarith)
      have hθ' : 2 * θ * a = a / 4 + η * a := by rw [hθ]; ring
      linarith
  · obtain ⟨h00, h01, h10, h11⟩ := growth_corners ⟨e, he₂₅⟩ ⟨j, hj₁.trans_lt he₂₅⟩
      hD hj₀ hj₁ hex
    let α := ρ - 4 / 13
    let β := 1 / 2 + min (1 / 4) (1 / 2 - (2 * ρ - η)) - 4 * ρ
    have cast_corner {v b : ℚ}
        (h : ((j : ℚ) / e - 4 / 13) * v + growthCoeff e j * b ≤ -77 / 2000) :
        α * (v : ℝ) + β * (b : ℝ) ≤ -77 / 2000 := by
      have hR : ((((j : ℚ) / e - 4 / 13) * v + growthCoeff e j * b : ℚ) : ℝ) ≤
          ((-77 / 2000 : ℚ) : ℝ) := by exact_mod_cast h
      simpa [α, β, ρ, η, growthCoeff, Rat.cast_min] using hR
    have h := Row19.le_of_corners (α := α) (β := β) (γ := -77 / 2000) hs₀ hs₁ ha₀ ha₁
      (by simpa using cast_corner h00) (by simpa using cast_corner h01)
      (by simpa using cast_corner h10) (by simpa using cast_corner h11)
    dsimp [α, β] at h
    linarith

end Erdos361.Reciprocal
