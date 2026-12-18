module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideBridge
import Erdos361.Exact.ElevenSideDoubled
import Erdos361.Exact.ElevenSideGrowthCore
import Erdos361.Exact.ElevenSideGrowthRight
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Excluding the growth regions on both sides of seven twenty-thirds -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row21

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem eleven_side_growth_left (D : ElevenSideData U S P a s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a < min (8 / 125) (8 * bound s / 7)) : False := by
  obtain ⟨h₈, h₇⟩ := lt_min_iff.mp ha₁
  apply eleven_side_growth D ha₀ h₈.le (eleven_side_doubled D (by linarith [D.hl]))
  rcases le_total a (s / 5) with h | h
  · exact eleven_side_left_bridge D hs₁ ha₀ h
  · rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (s - 4 * a) (by linarith)]
    linarith

theorem eleven_side_growth_right (D : ElevenSideData U S P a s) (hs₀ : 7 / 23 < s)
    (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ 63 / 1000) : False := by
  apply eleven_side_growth D ha₀ (by linarith) (eleven_side_doubled D (by linarith))
  rcases le_total a (s / 5) with h | h
  · exact eleven_side_right_bridge D.hP D.hD hs₀.le D.hu ha₀ h
  · rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (s - 4 * a) (by linarith)]
    unfold bound
    linarith

end Erdos361.Reciprocal
