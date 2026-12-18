module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.ThirdStability
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.P8Power
import all Erdos361.UpperBound.Rows.Row17.Large
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales on the plateau above one third

A top above one third leaves only the first Lev type. The triple
and fourfold intervals then force an injective projection whose
threefold power misses the target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A large minimum forces the entire interval from one quarter
through one third, including at the order-seven join. -/
theorem third_plateau_large (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 3 < s) (hu : s ≤ 13 / 36) (ha : 1 / 8 < a) (hm : P s = 1 / 12) :
    P (1 / 3) - P (1 / 4) = 1 / 12 := by
  have hp : 0 < P s := by linarith
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (by linarith) hp
  have htop := D.b_le
  rcases le_or_gt D.b (1 / 3) with hb | hb
  · have ht := profile_monotone hP.toIsProfile hb
    rw [← D.mass_eq] at ht
    have hz := third_profile hP hS (by norm_num : (13 : ℝ) / 40 < 1 / 3) le_rfl (by linarith)
    linarith [profile_monotone hP.toIsProfile hl.le]
  exfalso
  have hspan := D.span
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ D.d * (D.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd := D.d_pos
  have hk := D.k_pos
  have hd₂ := (Nat.le_mul_of_pos_right _ hk).trans hdk
  have hk₂ := (Nat.le_mul_of_pos_left _ hd).trans hdk
  have hdvd (d : ℕ) (h : d ∣ 60) : ∀ᶠ n in U, d ∣ n :=
    hS.mono fun _ hn => h.trans hn.1
  interval_cases hd' : D.d <;> interval_cases hk' : D.k
  · norm_num [hd', hk'] at hspan
    have h₃ : D.right 3 ≤ 1 := by
      by_contra! h
      apply D.no_straddle_of_dvd hP (h := 3) (by omega) (by simp [hd']) (hdvd _ (by simp [hd']))
      refine ⟨?_, h⟩
      norm_num [A10.PrefixDonor.left, hd', hk']
      linarith
    have h₄ : 1 ≤ D.left 4 := by
      by_contra! h
      apply D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd']) (hdvd _ (by simp [hd']))
      refine ⟨h, ?_⟩
      norm_num [A10.PrefixDonor.right, hd', hk']
      linarith
    norm_num [A10.PrefixDonor.right, hd', hk'] at h₃
    norm_num [A10.PrefixDonor.left, hd', hk'] at h₄
    have hclip := A10.projectedPower_window (h := 3) (t := D.b) hP hS
      (by linarith) (by linarith) (by decide) (by norm_num; linarith) Row17.triple_rank_cap
    have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (D.b - a) (by linarith)
    rw [windowMass, hz, sub_zero, ← D.mass_eq, max_eq_right (sub_nonneg.mpr D.b_ge)] at hclip
    rcases le_max_iff.mp hclip with h | h
    · have h' := h.trans (min_le_left _ _)
      norm_num at h'
      linarith
    · have h' := h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      linarith
  · apply D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd']) (hdvd _ (by simp [hd']))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk']
    exact ⟨by linarith, by linarith⟩
  · apply D.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd']) (hdvd _ (by simp [hd']))
    norm_num [hd', hk'] at hspan
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk']
    exact ⟨by linarith, by linarith⟩
  · omega

end Erdos361.Reciprocal
