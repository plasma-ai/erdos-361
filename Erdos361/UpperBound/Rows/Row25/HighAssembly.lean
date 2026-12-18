module

public import Erdos361.UpperBound.Rows.Row25.HighCell
import Erdos361.Certificates.Row25High.Rows
import Mathlib.Tactic.Linarith

/-! # The full High range of Row 25 -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared Certificates.Row25High

/-- The two ratio covers give the High scale band on multiples of 4620. -/
theorem scaled_high {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (s / 4) (1 / 10) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hn _ ha ha' hexcess
  have hdiv : ∀ᶠ n in U, 4620 ∣ n := hn.mono fun _ h => h.1
  have hs₀ : 0 < s := by linarith
  let z := a / s
  have hz₀ : 1 / 4 ≤ z := (le_div_iff₀ hs₀).mpr (by linarith)
  have hz₁ : z ≤ 11 / 25 := (div_le_iff₀ hs₀).mpr (by linarith)
  have hsl : ((41 / 180 : ℚ) : ℝ) ≤ s := by simpa using hs
  have hsh : s ≤ ((47 / 200 : ℚ) : ℝ) := by simpa using hs'
  have heq : z * s = a := div_mul_cancel₀ _ hs₀.ne'
  have hcover : ∃ r : CertifiedCell, (r.cell.sLo : ℝ) ≤ s ∧ s ≤ (r.cell.sHi : ℝ) ∧
      (r.cell.zLo : ℝ) ≤ z ∧ z ≤ (r.cell.zHi : ℝ) := by
    rcases le_total z (1 / 3) with hz | hz
    · exact slabCover_mem threeSlabs_cover hsl hsh (by simpa using hz₀) (by simpa using hz)
    · exact slabCover_mem twoSlabs_cover hsl hsh (by simpa using hz) (by simpa using hz₁)
  obtain ⟨r, hlo, hhi, hzl, hzh⟩ := hcover
  have hc : r.cell.Contains s a := by
    refine ⟨hlo, hhi, ?_, ?_, ha'⟩
    · rw [← heq]
      exact mul_le_mul_of_nonneg_right hzl hs₀.le
    · rw [← heq]
      exact mul_le_mul_of_nonneg_right hzh hs₀.le
  exact hexcess.not_ge (high_cell hP hdiv hc r.checked)

end Erdos361.Row25
