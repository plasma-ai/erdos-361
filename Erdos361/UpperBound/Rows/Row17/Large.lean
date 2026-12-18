module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row17Large.Cover
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.Rows.T1.Anchor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The large-minimum part of Row 17 -/

@[expose] public section

open Filter

namespace Erdos361.Row17

open Certificates.Row17Large (ramp gates_of_mem)
open Shared

private theorem triple_rank_cap : A10.PowerRankCap 3 (1 / 2) := by
  intro n e _ C hn he hno _ _ hrank _
  have h7 := A10.seven_le_of_not_dvd_sixty he fun h => hno (h.trans hn)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h7' : (7 : ℝ) ≤ e := by exact_mod_cast h7
  have hrank' : 3 * (C.card : ℝ) + 2 ≤ (e : ℝ) + 3 := by exact_mod_cast hrank
  rw [div_le_iff₀ he']
  linarith

/-- Large minimum scales satisfy the Row 17 ramp at every cutoff in the full band. -/
theorem large_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 13 / 36 ≤ s) (hhi : s ≤ 2 / 5) (ha : 1 / 8 ≤ a) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  change P s ≤ ramp s
  by_contra! hm
  have gates := gates_of_mem hlo hhi
  have hthird := T1.profile_le_third hP
    (hS.mono fun _ hn => ⟨(by decide : 6 ∣ 60).trans hn.1, hn.2⟩)
  have hmass : 1 / 12 < P s := gates.reciprocal.trans_lt hm
  have hpos : 0 < P s := by linarith
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (t := s) (by linarith) hpos
  have hb : 1 / 3 < D.b := by
    by_contra! h
    have hclip := profile_monotone hP.toIsProfile h
    rw [← D.mass_eq] at hclip
    linarith
  have htop := D.b_le
  have hspan := D.span
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! hn
    have hn' : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hlarge := mul_le_mul_of_nonneg_right hn' hpos.le
    linarith [gates.span]
  have hd_pos := D.d_pos
  have hk_pos := D.k_pos
  have hd_le := (Nat.le_mul_of_pos_right _ hk_pos).trans hdk
  have hk_le := (Nat.le_mul_of_pos_left _ hd_pos).trans hdk
  have hdvd (d : ℕ) (h : d ∣ 60) : ∀ᶠ n in U, d ∣ n :=
    hS.mono fun _ hn => h.trans hn.1
  interval_cases hd : D.d <;> interval_cases hk : D.k
  · have hL₃ : D.left 3 < 1 := by
      norm_num [A10.PrefixDonor.left, hd, hk]
      norm_num [hd, hk] at hspan
      linarith [gates.levThreeLeft]
    have hU₄ : 1 < D.right 4 := by
      norm_num [A10.PrefixDonor.right, hd, hk]
      linarith
    have hU₃ : D.right 3 ≤ 1 := by
      by_contra! h
      exact D.no_straddle_of_dvd hP (h := 3) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
        ⟨hL₃, h⟩
    have hL₄ : 1 ≤ D.left 4 := by
      by_contra! h
      exact D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
        ⟨h, hU₄⟩
    norm_num [A10.PrefixDonor.right, hd, hk] at hU₃
    norm_num [A10.PrefixDonor.left, hd, hk] at hL₄
    have hinj : D.b < 2 * a := by linarith [gates.injective]
    have hbud : 3 * D.b ≤ 1 + a := by linarith [gates.tripleBudget]
    have hclip := A10.projectedPower_window (h := 3) (t := D.b) hP hS
      (by linarith) (by linarith) (by decide) (by exact_mod_cast hbud) triple_rank_cap
    have hbelow : P (D.b - a) = 0 :=
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
    rw [windowMass, hbelow, sub_zero, ← D.mass_eq, max_eq_right (sub_nonneg.mpr D.b_ge)] at hclip
    rcases le_max_iff.mp hclip with h | h
    · have h' := h.trans (min_le_left _ _)
      norm_num at h'
      linarith [gates.reciprocal]
    · have h' := h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2))
      linarith [gates.bounded]
  · apply D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith [gates.levFourLeft], by linarith [gates.levFourRight]⟩
  · apply D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd]) (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    norm_num [hd, hk] at hspan
    exact ⟨by linarith [gates.levEvenLeft], by linarith⟩
  · omega

/-- The scale-restricted upper bound for the large-minimum part of Row 17. -/
theorem large_scaled {s : ℝ} (hlo : 13 / 36 ≤ s) (hhi : s ≤ 2 / 5) :
    ScaledPrefixBound 60 s ((3 * s - 1 / 2) / 7) (1 / 8) s := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha _ hexcess
  exact hexcess.not_ge (large_profile hP hS hlo hhi ha)

end Erdos361.Row17
