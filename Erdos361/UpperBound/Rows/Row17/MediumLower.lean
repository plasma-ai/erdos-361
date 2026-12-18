module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row17.MediumLowerGeometry
import Erdos361.UpperBound.Rows.Row17.MediumLowerProfiles
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 17 for lower cutoffs and medium minimum scales -/

@[expose] public section

open Filter

namespace Erdos361.Row17

/-- The medium minimum range at lower Row 17 cutoffs stays below the central seven ramp. -/
theorem medium_lower_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) (ha₀ : 1 / 10 ≤ a) (ha₁ : a ≤ 1 / 8) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  let τ := max s (3 * a)
  have hτ₀ : 3 * a ≤ τ := le_max_right _ _
  have hτ₁ : τ ≤ 3 / 8 := max_le hs₁ (by linarith only [ha₁])
  obtain ⟨D⟩ := exists_lowerCutoffs hP ha₀ hτ₀ hτ₁
  obtain ⟨hFour, hFourCases⟩ := D.middle_caps hP h60
  obtain ⟨hMix, hMixCases⟩ := D.mixed_caps hP h60 rfl hs₀ hs₁ ha₀ ha₁ hFour
  have hsum : P τ = windowMass P a τ + windowMass P a (τ - a) + windowMass P a (τ - 2 * a) := by
    have ht := windowTelescoping hP τ 3 (by norm_num; linarith only [hτ₁, ha₀])
    norm_num [Finset.sum_range_succ] at ht
    exact ht
  apply (Shared.profile_monotone hP.toIsProfile (le_max_left s (3 * a))).trans
  rw [hsum]
  by_cases h : a ≤ 1 / 9
  · have hτ : τ = s := max_eq_left (by linarith only [h, hs₀])
    have hr : max 0 (τ - 3 * a) = s - 3 * a :=
      (max_eq_right (sub_nonneg.mpr hτ₀)).trans (by rw [hτ])
    rw [hr] at hFourCases
    exact lowerMedium_small hs₀ hs₁ h (D.outer_cap hP h60 ha₀ hτ₁) hFour hMix hFourCases
  · have h₉ : 1 / 9 ≤ a := le_of_not_ge h
    rcases hFourCases with hfixed | hdiv
    · have hr : max 0 (τ - 3 * a) = max 0 (s - 3 * a) := by
        rcases le_total s (3 * a) with h | h
        · change max 0 (max s (3 * a) - 3 * a) = _
          rw [max_eq_right h, sub_self, max_self, max_eq_left (sub_nonpos.mpr h)]
        · change max 0 (max s (3 * a) - 3 * a) = _
          rw [max_eq_left h]
      rw [hr] at hfixed
      exact lowerMedium_fixedFour hs₀ hs₁ h₉ ha₁ hMix hfixed
    · exact hMixCases h₉ hdiv

/-- The scale-restricted lower-band component of Row 17. -/
theorem medium_lower {s : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) :
    ScaledPrefixBound 60 s ((3 * s - 1 / 2) / 7) (1 / 10) (1 / 8) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha₀ ha₁ hexcess
  exact hexcess.not_ge (medium_lower_profile hP (hS.mono fun _ h => h.1) hs₀ hs₁ ha₀ ha₁)

end Erdos361.Row17
