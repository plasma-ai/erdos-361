module

public import Erdos361.Exact.SevenRightData
import Erdos361.Exact.SevenRightLowerTie
import all Erdos361.Exact.ThirdPlateauMid
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row17.MediumLowerGeometry
import Erdos361.UpperBound.Rows.Row17.MediumLowerProfiles
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Medium minima between thirteen thirty-sixths and three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Three copies fit through `(1+a)/3`. Beyond that point the
top window grows by at most the length of the omitted interval. -/
private theorem seven_right_lower_top (D : SevenRightData U S P a s) (ha : 0 < a)
    {τ : ℝ} (ht : 0 ≤ τ) :
    windowMass P a τ ≤ 3 * a / 8 + (τ - min τ ((1 + a) / 3)) := by
  let t := min τ ((1 + a) / 3)
  have hle : t ≤ τ := min_le_left _ _
  have hbudget : t ≤ (1 + a) / 3 := min_le_right _ _
  have h := A10.projectedPower_window (t := t) D.hP D.hS ha
    (le_min ht (by linarith)) (by decide) (by push_cast; linarith) third_plateau_power
  have hw : windowMass P a t ≤ 3 * a / 8 := by
    norm_num at h
    rcases h with ⟨h, -⟩ | h
    · linarith
    · linarith [min_le_left a (max 0 (t - a))]
  change windowMass P a τ ≤ 3 * a / 8 + (τ - t)
  unfold windowMass at hw ⊢
  linarith [profile_sub_le D.hP.toIsProfile hle,
    profile_monotone D.hP.toIsProfile (sub_le_sub_right hle a)]

/-- The middle and outer bounds force the minimum to be at least
one ninth. The trimmed triple and bottom bound then force equality
at the join and determine the mass of the bottom window. -/
private theorem seven_right_lower_params (D : SevenRightData U S P a s)
    (hl : 1 / 10 ≤ a) (hu : a ≤ 1 / 8) (hs : s ≤ 3 / 8) :
    s = 13 / 36 ∧ a = 1 / 9 ∧ P (s - 2 / 9) = 1 / 72 := by
  let τ := max s (3 * a)
  have hs₀ := D.hl
  have hm := D.hm
  have h60 := D.hS.mono fun _ h => h.1
  have hτ₀ : 3 * a ≤ τ := le_max_right _ _
  have hτ₁ : τ ≤ 3 / 8 := max_le hs (by linarith)
  have hτ : τ = s ∨ τ = 3 * a := max_choice _ _
  obtain ⟨E⟩ := Row17.exists_lowerCutoffs D.hP hl hτ₀ hτ₁
  obtain ⟨hfour, hcases⟩ := E.middle_caps D.hP h60
  have houter := E.outer_cap D.hP h60 hl hτ₁
  have hsum : P τ = windowMass P a τ + windowMass P a (τ - a) +
      windowMass P a (τ - 2 * a) := by
    have h := windowTelescoping D.hP τ 3 (by norm_num; linarith)
    norm_num [Finset.sum_range_succ] at h
    exact h
  have hmono := profile_monotone D.hP.toIsProfile (show s ≤ τ from le_max_left _ _)
  rcases hcases with hfixed | hgrow
  · have hmix := (E.mixed_caps D.hP h60 rfl hs₀ hs hl hu hfour).1
    rw [max_eq_right (sub_nonneg.mpr hτ₀)] at hfixed
    rcases hτ with h | h <;> linarith
  have ha : 1 / 9 ≤ a := by linarith
  have hbottom := Row17.lowerBottom_cap (t := τ - 2 * a) D.hP h60 hu
    (by linarith) (by linarith)
  have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (τ - 2 * a - a) (by linarith)
  rw [show windowMass P a (τ - 2 * a) = P (τ - 2 * a) by
    rw [windowMass, hzero, sub_zero]] at hsum
  have htop := seven_right_lower_top D (by linarith) (show 0 ≤ τ by linarith)
  rcases min_choice τ ((1 + a) / 3) with h | h
  · rw [h] at htop
    have he : a = 1 / 9 := by linarith
    have hτs : τ = s := max_eq_left (by linarith)
    refine ⟨by linarith, he, ?_⟩
    rw [show s - 2 / 9 = τ - 2 * a by linarith]
    linarith
  · rw [h] at htop
    rcases hτ with h | h <;> linarith

/-- Medium minima cannot attain equality through three eighths,
including the tie with the interval at thirteen thirty-sixths. -/
theorem seven_right_lower (D : SevenRightData U S P a s)
    (hl : 1 / 10 ≤ a) (hu : a ≤ 1 / 8) (hs : s ≤ 3 / 8) : SevenRightShape U S P s := by
  obtain ⟨rfl, rfl, he⟩ := seven_right_lower_params D hl hu hs
  exact (seven_right_lower_tie D he).elim

end Erdos361.Reciprocal
