module

public import Erdos361.UpperBound.Rows.Row25.UpperRatioDirect
public import Erdos361.UpperBound.Rows.Row25.UpperShoulder
import Erdos361.UpperBound.Rows.Row25.HighCell
import Erdos361.Certificates.Row25Upper.Five
import Erdos361.Certificates.Row25Upper.Four
import Erdos361.Certificates.Row25Upper.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The direct part of the upper ratio band of Row 25 -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared Certificates.Row25High Certificates.Row25Upper

private theorem scaled_upperDirect_of_cover {s : ℝ} {zl zh : ℚ} {rs : List DirectSlab}
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (hzh : (zh : ℝ) ≤ 1 / 4)
    (hc : directSlabCoverOK (41 / 180) (47 / 200) zl zh rs = true) :
    ScaledPrefixBound 4620 s (bound s) ((zl : ℝ) * s) ((zh : ℝ) * s) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hn _ ha ha' hexcess
  have hdiv : ∀ᶠ n in U, 4620 ∣ n := hn.mono fun _ h => h.1
  have hs₀ : 0 < s := by linarith
  let z := a / s
  have hzl : (zl : ℝ) ≤ z := (le_div_iff₀ hs₀).mpr ha
  have hzh' : z ≤ (zh : ℝ) := (div_le_iff₀ hs₀).mpr ha'
  have hsl : ((41 / 180 : ℚ) : ℝ) ≤ s := by simpa using hs
  have hsh : s ≤ ((47 / 200 : ℚ) : ℝ) := by simpa using hs'
  have heq : z * s = a := div_mul_cancel₀ _ hs₀.ne'
  obtain ⟨r, hlo, hhi, hlow, hhigh⟩ := directSlabCover_mem hc hsl hsh hzl hzh'
  have hr : r.direct.cell.Contains s a := by
    refine ⟨hlo, hhi, ?_, ?_, ?_⟩
    · rw [← heq]
      exact mul_le_mul_of_nonneg_right hlow hs₀.le
    · rw [← heq]
      exact mul_le_mul_of_nonneg_right hhigh hs₀.le
    · linarith only [ha', hs', mul_le_mul_of_nonneg_right hzh hs₀.le]
  exact hexcess.not_ge (upperRatio_direct_cell hP hdiv hr r.checked)

private theorem scaled_upperDual_of_cover {s : ℝ} {sl sh zl zh : ℚ} {rs : List Slab}
    (hs : (sl : ℝ) ≤ s) (hs' : s ≤ (sh : ℝ)) (hs₀ : 0 < s) (hsHi : s ≤ 47 / 200)
    (hzh : (zh : ℝ) ≤ 1 / 4) (hc : slabCoverOK sl sh zl zh rs = true) :
    ScaledPrefixBound 4620 s (bound s) ((zl : ℝ) * s) ((zh : ℝ) * s) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hn _ ha ha' hexcess
  have hdiv : ∀ᶠ n in U, 4620 ∣ n := hn.mono fun _ h => h.1
  let z := a / s
  have hzl : (zl : ℝ) ≤ z := (le_div_iff₀ hs₀).mpr ha
  have hzh' : z ≤ (zh : ℝ) := (div_le_iff₀ hs₀).mpr ha'
  have heq : z * s = a := div_mul_cancel₀ _ hs₀.ne'
  obtain ⟨r, hlo, hhi, hlow, hhigh⟩ := slabCover_mem hc hs hs' hzl hzh'
  have hr : r.cell.Contains s a := by
    refine ⟨hlo, hhi, ?_, ?_, ?_⟩
    · rw [← heq]
      exact mul_le_mul_of_nonneg_right hlow hs₀.le
    · rw [← heq]
      exact mul_le_mul_of_nonneg_right hhigh hs₀.le
    · linarith only [ha', hsHi, mul_le_mul_of_nonneg_right hzh hs₀.le]
  exact hexcess.not_ge (high_cell hP hdiv hr r.checked)

/-- The moving donor duals cover the middle part of the upper ratio band. -/
theorem scaled_upperMiddle {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (367 / 1600 * s) (497 / 2000 * s) := by
  simpa using scaled_upperDual_of_cover (by simpa using hs) (by simpa using hs')
    (by linarith only [hs]) hs' (by norm_num) middleSlabs_cover

/-- The direct five- and four-window comparisons cover the lower part of the upper ratio band. -/
theorem scaled_upperDirect {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (1593 / 8000 * s) (367 / 1600 * s) := by
  have hfive : ScaledPrefixBound 4620 s (bound s) (1593 / 8000 * s) (1 / 5 * s) := by
    simpa using scaled_upperDirect_of_cover hs hs' (by norm_num) fiveSlabs_cover
  have hfour : ScaledPrefixBound 4620 s (bound s) (1 / 5 * s) (367 / 1600 * s) := by
    simpa using scaled_upperDirect_of_cover hs hs' (by norm_num) fourSlabs_cover
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_total a (1 / 5 * s) with h | h
  · exact ⟨_, _, hlo, h, hfive⟩
  · exact ⟨_, _, h, hhi, hfour⟩

/-- The direct rows, donor duals and shoulder cover the full upper ratio band. -/
theorem scaled_upperRatio {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (1593 / 8000 * s) (s / 4) := by
  apply scaled_upperRatio_of_remainder hs hs'
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_total a (367 / 1600 * s) with h | h
  · exact ⟨_, _, hlo, h, scaled_upperDirect hs hs'⟩
  · exact ⟨_, _, h, hhi, scaled_upperMiddle hs hs'⟩

end Erdos361.Row25
