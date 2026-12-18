module

public import Erdos361.UpperBound.Rows.Row26.LeftGrowthDonor
import all Erdos361.UpperBound.Rows.Row26.LeftGrowthHoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict mass loss from the reflected holes below 119/2000 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row26 Shared Certificates.LevBranches

/-- The weak lower bound on the retained prefix still puts every
listed hole inside its reflected Lev interval. -/
private theorem ten_side_mid_endpoints {s a b p : ℝ} (hs₀ : 133 / 440 ≤ s)
    (ha : a ≤ 119 / 2000) (hlo : a + p ≤ b) (hU : levU 1 1 16 b a p ≤ 1)
    (hL : 1 ≤ levL 1 1 17 b a p) (hex : bound s ≤ 7 * a / 8 + p) :
    42 / 715 ≤ a ∧ ∀ h : ℕ, 2 ≤ h →
      levL 1 1 h b a p ≤ (lowerEndBound h : ℝ) ∧ (upperEndBound h : ℝ) ≤ levU 1 1 h b a p := by
  unfold bound at hex
  norm_num [levL, levU] at hU hL
  have ha₀ : (42 / 715 : ℝ) ≤ a := by linarith only [hs₀, hex, hU, hL]
  have hL4 : 2 * a + 2 * b - 2 * p ≤ (2631 / 11000 : ℝ) := by linarith only [hs₀, ha, hex, hU]
  have hU3 : (1389 / 7480 : ℝ) ≤ 2 * a + b + 2 * p := by linarith only [hs₀, hlo, hex, hL]
  have hd : 0 ≤ b - a - p := by linarith only [hlo]
  refine ⟨ha₀, fun h hh => ?_⟩
  have h₀ : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  constructor
  · rcases (show h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | h₄
    · norm_num [lowerEndBound, levL]
      linarith only [hs₀, ha, hex, hU]
    · norm_num [lowerEndBound, levL]
      linarith only [hs₀, ha, hex, hU]
    · have h₄R : (4 : ℝ) ≤ h := by exact_mod_cast h₄
      norm_num [lowerEndBound, show h ≠ 2 by omega, show h ≠ 3 by omega, levL]
      nlinarith only [mul_le_mul_of_nonneg_left hL4 h₀, mul_nonneg (sub_nonneg.mpr h₄R) hd]
  · rcases (show h = 2 ∨ 3 ≤ h by omega) with rfl | h₃
    · norm_num [upperEndBound, levU]
      linarith only [hs₀, hex, ha₀]
    · have h₃R : (3 : ℝ) ≤ h := by exact_mod_cast h₃
      norm_num [upperEndBound, show h ≠ 2 by omega, levU]
      nlinarith only [mul_le_mul_of_nonneg_left hU3 h₀, mul_nonneg (sub_nonneg.mpr h₃R) hd]

/-- The disjoint holes leave strictly less than three fifty-fifths
of the target available, even at the left endpoint. -/
theorem ten_side_mid_holes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s b p : ℝ} (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (ha : a ≤ 119 / 2000) (hlo : a + p ≤ b)
    (hU : levU 1 1 16 b a p ≤ 1) (hL : 1 ≤ levL 1 1 17 b a p)
    (hex : bound s ≤ 7 * a / 8 + p) : P s < bound s := by
  obtain ⟨ha₀, hends⟩ := ten_side_mid_endpoints hs₀ ha hlo hU hL hex
  have hp := charge hP holes_chain (fun H _ hready => by
    obtain ⟨hh, huv, hgv, hL, hU⟩ := hready
    obtain ⟨hl, hu⟩ := hends H.arity hh
    exact leftUnit_profile_eq hP hfill (by exact_mod_cast huv)
      (by unfold Hole.right; positivity) hh (by exact_mod_cast hgv)
      (hl.trans_lt (by exact_mod_cast hL)) (lt_of_lt_of_le (by exact_mod_cast hU) hu))
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (42 / 715) ha₀
  have hnum : ((7 / 23 - 42 / 715 - (holes.map Hole.length).sum : ℚ) : ℝ) <
      ((3 / 55 : ℚ) : ℝ) := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at hnum hp
  unfold bound
  linarith only [hp, hz, hnum, profile_monotone hP.toIsProfile hs₁, hs₀]

end Erdos361.Reciprocal
