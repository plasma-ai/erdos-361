module

public import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Rows.Row2.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Terminal minimum scales at three tenths -/

@[expose] public section

namespace Erdos361.A16

/-- The fourth projected word and centered windows prove the endpoint bound from
minimum scale `213 / 1505` onward. -/
theorem terminal : ScaledPrefixBound 420 (3 / 10) (3 / 55) (213 / 1505) (3 / 10) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha hcut hex
  have ha0 : 0 < a := by linarith
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_cases hsmall : a ≤ 1 / 5
  · let t : ℝ := (1 + a) / 4
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have htC : t ≤ 3 / 10 := by dsimp [t]; linarith
    have hwindow := Row2.fourth_window hP (hS.mono fun _ hn => hn.1)
      (hS.mono fun _ hn => hn.2) ha0 ht0 (show 4 * t ≤ 1 + a by dsimp [t]; linarith)
    unfold windowMass at hwindow
    have hshell := Shared.profile_sub_le hP.toIsProfile htC
    have hbound : P (3 / 10) ≤ 1 / 20 + a / 44 + P (t - a) := by
      dsimp [t] at hwindow hshell ⊢
      linarith
    by_cases hseven : a ≤ 1 / 7
    · have hd : 0 ≤ 1 / 7 - a := sub_nonneg.mpr hseven
      have hdonor := Row20.centered_le_radius hP ha0 (h := 7) (by decide) hd
        (by norm_num) (by norm_num; linarith)
      norm_num at hdonor
      rw [hzero a le_rfl] at hdonor
      have hlow := Shared.profile_monotone hP.toIsProfile
        (show t - a ≤ 1 / 7 + (1 / 7 - a) by dsimp [t]; linarith)
      linarith
    · rw [hzero _ (show t - a ≤ a by dsimp [t]; linarith)] at hbound
      linarith
  · have hcenter := Row20.centered_le_radius hP ha0 (h := 4) (ρ := 1 / 20)
      (by decide) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hcenter
    rw [hzero (1 / 5) (le_of_not_ge hsmall)] at hcenter
    linarith

end Erdos361.A16
