module

public import Erdos361.UpperBound.Anchors.A16.Top
public import Erdos361.UpperBound.Rows.Row2.Terminal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exterior tail at the geometric anchor -/

@[expose] public section

namespace Erdos361.Row20

private theorem anchor_tail_seven :
    ScaledPrefixBound 420 anchor benchmark (213 / 1505) (1 / 7) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hex
  have ha₀ : 0 < a := by linarith
  let t : ℝ := (1 + a) / 4
  have ht₀ : 0 ≤ t := by dsimp [t]; linarith
  have ht₁ : t ≤ anchor := by norm_num [t, anchor]; linarith
  have hfour := Row2.fourth_window hP (hS.mono fun _ hn => hn.1)
    (hS.mono fun _ hn => hn.2) ha₀ ht₀ (by dsimp [t]; linarith : 4 * t ≤ 1 + a)
  have hsites := Shared.profile_sub_le hP.toIsProfile ht₁
  have hseven := centered_le_radius hP ha₀ (h := 7) (by decide)
    (sub_nonneg.mpr ha') (by norm_num) (by norm_num; linarith)
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  norm_num at hseven
  rw [hzero a le_rfl] at hseven
  have hsmall := Shared.profile_monotone hP.toIsProfile
    (show t - a ≤ 1 / 7 + (1 / 7 - a) by dsimp [t]; linarith)
  unfold windowMass at hfour
  norm_num [benchmark, anchor, t] at hex hsites hfour
  dsimp [t] at hsmall
  linarith

/-- The fourfold quotient, the centered sevenfold donor and the terminal
reflection prove the full upper exterior at the geometric anchor. -/
theorem anchor_upper_exterior : ScaledPrefixBound 420 anchor benchmark (9 / 65) anchor := by
  apply ScaledPrefixBound.of_cover
  intro a ha ha'
  by_cases h₀ : a ≤ 213 / 1505
  · exact ⟨_, _, ha, h₀, A16.upperExterior_at_anchor⟩
  by_cases h₁ : a ≤ 1 / 7
  · exact ⟨_, _, le_of_not_ge h₀, h₁, anchor_tail_seven⟩
  exact ⟨_, _, le_of_not_ge h₁, ha', Row2.terminal⟩

end Erdos361.Row20
