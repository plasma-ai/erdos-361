module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row17MediumLower.Sound
import Erdos361.UpperBound.Anchors.A10.Donor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The lower middle-minimum scalar comparisons and the bottom Lev bound -/

@[expose] public section

namespace Erdos361.Row17

open Filter
open Certificates.Row17MediumLower (rectangle_sound boundedFour_ok largeMixed_ok join_bound)
open Certificates (NQ)

/-- In the lower cutoff band, a bottom donor with span at most three times
the distance to the eightfold reciprocal scale has mass at most that distance. -/
theorem lowerBottom_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (ha : a ≤ 1 / 8) (ht : 0 ≤ t) (hspan : t - a ≤ 3 * (1 / 8 - a)) :
    P t ≤ 1 / 8 - a := by
  by_contra! hp
  have hp₀ : 0 < P t := by linarith only [hp, ha]
  obtain ⟨D⟩ := A10.exists_prefixDonor hP ht hp₀
  have hwidth : D.b - a ≤ 3 * (1 / 8 - a) := by linarith only [D.b_le, hspan]
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hmul := mul_le_mul_of_nonneg_right h₃ hp₀.le
    linarith only [hmul, D.span, hwidth, hp]
  have hd : D.d ≤ 2 := (Nat.le_mul_of_pos_right _ D.k_pos).trans hdk
  have hk : D.k ≤ 2 := (Nat.le_mul_of_pos_left _ D.d_pos).trans hdk
  have hd₀ := D.d_pos
  have hk₀ := D.k_pos
  have hdvd (d : ℕ) (h : d ∣ 60) : ∀ᶠ n in U, d ∣ n := h60.mono fun _ hn => h.trans hn
  have hpositive : 0 < 1 / 8 - a := by
    by_contra! h
    have hdR : (0 : ℝ) < (D.d : ℝ) * D.k := mul_pos (Nat.cast_pos.mpr hd₀) (Nat.cast_pos.mpr hk₀)
    linarith only [h, hwidth, D.span, mul_pos hdR hp₀]
  have hS := D.span
  interval_cases hD : D.d <;> interval_cases hK : D.k
  · refine D.no_straddle_of_dvd hP (h := 8) (by omega) (by simp [hD])
      (hdvd _ (by simp [hD])) ⟨?_, ?_⟩
    · norm_num [A10.PrefixDonor.left, hD, hK]
      linarith only [hwidth, hp, hpositive]
    · norm_num [A10.PrefixDonor.right, hD, hK]
      norm_num [hD, hK] at hS
      linarith only [hS, hp, hpositive]
  · refine D.no_straddle_of_dvd hP (h := 8) (by omega) (by simp [hD])
      (hdvd _ (by simp [hD])) ⟨?_, ?_⟩
    · norm_num [A10.PrefixDonor.left, hD, hK]
      linarith only [hwidth, hp, hpositive]
    · norm_num [A10.PrefixDonor.right, hD, hK]
      norm_num [hD, hK] at hS
      linarith only [hS, hp, hpositive]
  · refine D.no_straddle_of_dvd hP (h := 8) (by omega) (by simp [hD])
      (hdvd _ (by simp [hD])) ⟨?_, ?_⟩
    · norm_num [A10.PrefixDonor.left, hD, hK]
      linarith only [hwidth, hp, hpositive]
    · norm_num [A10.PrefixDonor.right, hD, hK]
      norm_num [hD, hK] at hS
      linarith only [hS, hp, hpositive]
  · omega

/-- The lower half of the minimum band uses the outer half-period bound and
the two possible contributions from its middle window. -/
theorem lowerMedium_small {a s v₀ v₁ v₂ : ℝ}
    (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8) (ha : a ≤ 1 / 9)
    (hOuter : v₀ + v₂ ≤ a / 2) (hFour : v₁ ≤ (2 / 7) * a)
    (hMixed : v₀ + v₁ ≤ (37 / 56) * a)
    (hfourCases : v₂ ≤ (2 / 7) * (s - 3 * a) ∨ v₁ ≤ a / 4) :
    v₀ + v₁ + v₂ ≤ (3 * s - 1 / 2) / 7 := by
  rcases hfourCases with hfixed | hgrow
  · by_cases h : a ≤ 7 / 66
    · linarith only [hs₀, hOuter, hFour, h]
    · linarith only [join_bound hs₀ hs₁, hMixed, hfixed, le_of_lt (lt_of_not_ge h)]
  · linarith only [hs₀, hOuter, hgrow, ha]

/-- A fixed fourfold quotient has a uniform cap on the upper half of the minimum band. -/
theorem lowerMedium_fixedFour {a s v₀ v₁ v₂ : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8)
    (ha₀ : 1 / 9 ≤ a) (ha₁ : a ≤ 1 / 8) (hmix : v₀ + v₁ ≤ (37 / 56) * a)
    (hbottom : v₂ ≤ (2 / 7) * max 0 (s - 3 * a)) :
    v₀ + v₁ + v₂ ≤ (3 * s - 1 / 2) / 7 := by
  have h := rectangle_sound boundedFour_ok ha₀ ha₁ hs₀ hs₁
  norm_num [NQ.val_ofFrac] at h
  linarith only [h, hmix, hbottom]

/-- The uncharged large fixed mixed quotient bound applies when the fourfold quotient diverges. -/
theorem lowerMedium_largeMixed {a s v₀ v₁ v₂ : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 3 / 8)
    (ha₀ : 1 / 9 ≤ a) (ha₁ : a ≤ 1 / 8) (hmix : v₀ + v₁ ≤ (9 / 14) * a)
    (hbottom : v₂ ≤ (29 / 84) * max 0 (s - 3 * a)) :
    v₀ + v₁ + v₂ ≤ (3 * s - 1 / 2) / 7 := by
  have h := rectangle_sound largeMixed_ok ha₀ ha₁ hs₀ hs₁
  norm_num [NQ.val_ofFrac] at h
  linarith only [h, hmix, hbottom]

end Erdos361.Row17
