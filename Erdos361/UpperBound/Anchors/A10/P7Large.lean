module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The large-minimum P7 bound at three tenths -/

@[expose] public section

open Filter

namespace Erdos361.A10

/-- For least scales between `3/20` and `3/10` on multiples of sixty, the prefix at
three tenths has limiting mass at most `33/580`. -/
theorem p7Large_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 3 / 20 ≤ a)
    (hac : a ≤ 3 / 10) : P (3 / 10) ≤ 33 / 580 := by
  have ha0 : 0 < a := by linarith
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hcenter {r : ℝ} (hr : 0 ≤ r) (hlo : 1 / 4 - r ≤ a) (hhi : a ≤ 1 / 4 + r) :
      P (1 / 4 + r) ≤ r := by
    have h := Row20.centered_le_radius hP ha0 (h := 4) (by decide) hr
      (by simpa using hlo) (by simpa using hhi)
    norm_num at h
    rw [hzero _ hlo] at h
    linarith
  by_cases hafifth : a ≤ 1 / 5
  · let t : ℝ := (1 + a) / 4
    have ht : t ≤ 3 / 10 := by dsimp [t]; linarith
    have hwin := fourfold_window hP (leastPositive_actualPeriod hP ha0) h60
      (show 0 ≤ t by dsimp [t]; linarith) (show 4 * t ≤ 1 + a by dsimp [t]; linarith)
    unfold windowMass at hwin
    rw [hzero _ (show t - a ≤ a by dsimp [t]; linarith)] at hwin
    have hshell := Shared.profile_sub_le hP.toIsProfile ht
    have hbound : P (3 / 10) ≤ 1 / 20 + a / 28 := by dsimp [t] at *; linarith
    have hrad : 0 ≤ 1 / 4 - a := by linarith
    have hcent := hcenter hrad (by linarith) (by linarith)
    have href := (Shared.profile_monotone hP.toIsProfile
      (show (3 : ℝ) / 10 ≤ 1 / 4 + (1 / 4 - a) by linarith)).trans hcent
    by_cases hcross : a ≤ 28 / 145
    · linarith
    · linarith
  · have h := hcenter (r := 1 / 20) (by norm_num) (by linarith) (by linarith)
    norm_num at h
    linarith

/-- The A10 P7 anchor for large minimum scales. -/
theorem p7Large_scaled : ScaledPrefixBound 60 (3 / 10) (33 / 580) (3 / 20) (3 / 10) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha hac hex
  exact (p7Large_profile hP (hS.mono fun _ hn => hn.1) ha hac).not_gt hex

end Erdos361.A10
