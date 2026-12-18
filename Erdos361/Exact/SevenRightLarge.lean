module

public import Erdos361.Exact.SevenRightData
import Erdos361.Exact.ThirdPlateauLarge
import all Erdos361.Exact.ThirdPlateauMid
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.Rows.Row17.MediumLowerProfiles
import Erdos361.UpperBound.Rows.T1.Anchor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales on the order-seven ramp below two fifths

Above the join the translated Lev intervals leave one case,
excluded by triple projection. At the join the interval can occur,
but a minimum of one eighth gives a strict loss in two windows.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At minimum one eighth, the triple and fourfold projections
together bound the entire prefix up to three eighths. -/
private theorem seven_right_eighth (hP : StandingProfile U S P (1 / 8))
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) :
    P (3 / 8) < 1 / 12 := by
  obtain ⟨D⟩ := Row17.exists_lowerCutoffs (τ := 3 / 8) hP (by norm_num) (by norm_num) le_rfl
  have h₁ := (D.middle_caps hP (hS.mono fun _ hn => hn.1)).1
  have h₀ := A10.projectedPower_window (t := 3 / 8) hP hS (by norm_num) (by norm_num)
    (by decide) (by norm_num) third_plateau_power
  have hz := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale (1 / 8) le_rfl
  unfold windowMass at h₀ h₁
  norm_num at h₀ h₁
  linarith

/-- On the open ramp the fourfold upper endpoint is strictly
above the target even at the minimum scale one eighth. -/
private theorem seven_right_large_open (D : SevenRightData U S P a s)
    (hl : 13 / 36 < s) (ha : 1 / 8 ≤ a) : False := by
  have hu := D.hu
  have hm := D.hm
  have hp : 0 < P s := by linarith
  obtain ⟨X⟩ := A10.exists_prefixDonor D.hP (by linarith) hp
  have htop := X.b_le
  have hb : 1 / 3 < X.b := by
    by_contra! h
    have hthird := T1.profile_le_third D.hP
      (D.hS.mono fun _ hn => ⟨(by decide : 6 ∣ 60).trans hn.1, hn.2⟩)
    linarith [profile_monotone D.hP.toIsProfile h, X.mass_eq]
  have hspan := X.span
  have hdk : X.d * X.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd := X.d_pos
  have hk := X.k_pos
  have hd₂ := (Nat.le_mul_of_pos_right _ hk).trans hdk
  have hk₂ := (Nat.le_mul_of_pos_left _ hd).trans hdk
  have hdvd (d : ℕ) (h : d ∣ 60) : ∀ᶠ n in U, d ∣ n :=
    D.hS.mono fun _ hn => h.trans hn.1
  have h₄ := X.no_straddle_of_dvd D.hP (h := 4) (by omega) (by interval_cases X.d <;> decide)
    (hdvd _ (by interval_cases X.d <;> decide))
  interval_cases hd' : X.d <;> interval_cases hk' : X.k
  · norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₄
    norm_num [hd', hk'] at hspan
    have h₃ := X.no_straddle_of_dvd D.hP (h := 3) (by omega) (by simp [hd']) (hdvd _ (by simp [hd']))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₃
    have hright : 2 * a + X.b + 2 * P s ≤ 1 := by
      by_contra! h
      have := h₃ (by linarith)
      linarith
    have hleft : 1 ≤ 2 * a + 2 * X.b - 2 * P s := by
      by_contra! h
      have := h₄ (by linarith)
      linarith
    have hclip := A10.projectedPower_window (t := X.b) D.hP D.hS
      (by linarith) (by linarith) (by decide) (by norm_num; linarith) third_plateau_power
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (X.b - a) (by linarith)
    rw [windowMass, hz, sub_zero, ← X.mass_eq, max_eq_right (sub_nonneg.mpr X.b_ge)] at hclip
    rcases le_max_iff.mp hclip with h | h
    · have h' := h.trans (min_le_left _ _)
      norm_num at h'
      linarith
    · linarith [h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))]
  · norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₄
    have := h₄ (by linarith)
    linarith
  · norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₄
    norm_num [hd', hk'] at hspan
    have := h₄ (by linarith)
    linarith
  · omega

/-- At a large minimum only the interval at the join is possible. -/
theorem seven_right_large (D : SevenRightData U S P a s) (ha : 1 / 8 ≤ a) :
    SevenRightShape U S P s := by
  rcases D.hl.eq_or_lt with hs | hs
  · have hm : P s = 1 / 12 := by linarith [D.hm]
    rcases ha.eq_or_lt with rfl | h
    · linarith [seven_right_eighth D.hP D.hS,
        profile_monotone D.hP.toIsProfile (show s ≤ 3 / 8 by linarith)]
    exact Or.inl ⟨hs.symm, third_plateau_large D.hP D.hS (by linarith) hs.ge h hm⟩
  exact False.elim (seven_right_large_open D hs ha)

end Erdos361.Reciprocal
