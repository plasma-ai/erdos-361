module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row17.MediumLowerGeometry
import Erdos361.UpperBound.Rows.Row17.MediumLowerProfiles
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Three windows on the plateau above one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- When the triple sumset misses a target divisible by sixty, the
support occupies at most three eighths of the stabilizer quotient. -/
private theorem third_plateau_power : A10.PowerRankCap 3 (3 / 8) := by
  intro n e _ C h60 he hno _ _ hcard _
  have h7 := A10.seven_le_of_not_dvd_sixty he fun h => hno (h.trans h60)
  have h : 8 * C.card ≤ 3 * e := by omega
  have hr : (8 : ℝ) * C.card ≤ 3 * e := by exact_mod_cast h
  rw [div_le_iff₀ (Nat.cast_pos.mpr he)]
  linarith

/-- On the middle range the fourfold quotient must grow without
bound. Its limiting rate and the bottom donor bound force equality
at one ninth and determine the mass two periods below the cutoff. -/
theorem third_plateau_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 3 < s) (hu : s < 13 / 36) (hm : P s = 1 / 12)
    (ha : 1 / 9 ≤ a) (hb : a ≤ 1 / 8) :
    a = 1 / 9 ∧ P (s - 2 / 9) = 1 / 72 := by
  let τ := max s (3 * a)
  have hs : s ≤ τ := le_max_left _ _
  have hτ₀ : 3 * a ≤ τ := le_max_right _ _
  have hτ₁ : τ ≤ 3 / 8 := max_le (by linarith) (by linarith)
  have hbudget : 3 * τ ≤ 1 + a := by
    rcases max_choice s (3 * a) with h | h <;> change τ = _ at h <;> linarith
  have h60 := hS.mono fun _ hn => hn.1
  obtain ⟨D⟩ := Row17.exists_lowerCutoffs hP (by linarith) hτ₀ hτ₁
  obtain ⟨hFour, hCases⟩ := D.middle_caps hP h60
  have htop : windowMass P a τ ≤ 3 * a / 8 := by
    have h := A10.projectedPower_window (t := τ) hP hS (by linarith) (by linarith)
      (by decide) (by simpa using hbudget) third_plateau_power
    norm_num at h
    rcases h with ⟨h, -⟩ | h
    · linarith
    · linarith [min_le_left a (max 0 (τ - a))]
  have hsum : P τ = windowMass P a τ + windowMass P a (τ - a) + P (τ - 2 * a) := by
    unfold windowMass
    rw [show τ - a - a = τ - 2 * a by ring]
    ring
  have hmono := Shared.profile_monotone hP.toIsProfile hs
  rcases hCases with hfixed | hgrow
  · have hbot : windowMass P a (τ - 2 * a) = P (τ - 2 * a) := by
      unfold windowMass
      rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
        (τ - 2 * a - a) (by linarith), sub_zero]
    rw [hbot, max_eq_right (sub_nonneg.mpr hτ₀)] at hfixed
    rcases max_choice s (3 * a) with h | h <;> change τ = _ at h <;> linarith
  · have hbot := Row17.lowerBottom_cap (t := τ - 2 * a) hP h60 hb (by linarith) (by linarith)
    have he : a = 1 / 9 := by linarith
    refine ⟨he, ?_⟩
    have hτ : τ = s := max_eq_left (by linarith)
    rw [show s - 2 / 9 = τ - 2 * a by linarith]
    linarith

end Erdos361.Reciprocal
