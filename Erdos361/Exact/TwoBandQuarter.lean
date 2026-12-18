module

public import Erdos361.Exact.TwoBandQuarterWindow
import Erdos361.Exact.TwoBandQuarterFour
import Erdos361.Exact.TwoBandQuarterOdd
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality at the two-band anchor for minima from 3/28 through 9/65 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

/-- The shorter prefix has step and parameter one, starting at
one eighth and filling the entire first band through one seventh. -/
theorem two_band_quarter_full {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (921 / 3080) = 3 / 56) (hp : WindowPairCap P a)
    (hl : 3 / 28 ≤ a) (hu : a ≤ 9 / 65) : P (1 / 7) - P (1 / 8) = 1 / 56 := by
  let t := if a ≤ 71 / 560 then anchor else quarterCutoff a
  have hlow (h : a ≤ 71 / 560) : (3 * benchmark - a) / 2 ≤ P (t - a) := by
    rw [show t = anchor from ite_eq_left h]
    exact two_band_quarter_four hP hS hl h hm
  have hhigh (h : 71 / 560 < a) :
      P (quarterCutoff a) - P (t - a) ≤ a / 4 ∧ quarterDonorFloor a ≤ P (t - a) ∧
        P (t - a) ≤ 1 / 7 - a := by
    rw [show t = quarterCutoff a from ite_eq_right h.not_ge]
    exact two_band_quarter_window hP hm hp h hu
  have hpos : 0 < P (t - a) := by
    rcases le_or_gt a (71 / 560) with h | h
    · exact lt_of_lt_of_le (by norm_num [benchmark]; linarith) (hlow h)
    · exact (quarterDonorFloor_pos h.le hu).trans_le (hhigh h).2.1
  have ht : 0 ≤ t - a := by
    by_contra! h
    exact hpos.ne' (Shared.profile_of_nonpos hP.toIsProfile h.le)
  obtain ⟨d, k, r, _, b, hd, hk, _, hb, htop, hw, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP ht hpos
  have hc : TwoBandQuarterTest a (b - a) (P (t - a)) d k := by
    intro i hi hdi hd₀ hlo
    by_contra! hhi
    obtain ⟨n, hf, hn, hnot⟩ := ((hfill i hi 1 1 hlo hhi).and (hS.and hP.omits)).exists
    exact hnot (hf n (by rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd₀.trans hn.1),
      (ZMod.natCast_eq_zero_iff i d).mpr hdi, zero_mul]) (by simp) (by simp))
  have hodd (hd' : d = 2) (hk' : k = 1) (ho : TwoBandQuarterOdd a (b - a) (P (t - a))) :
      False := by
    subst d k
    apply two_band_quarter_odd (r := r) hP hS hm hl hu ho
    intro i hi l u h₁ h₂
    have h := hfill i (by omega) l u
    norm_num at h
    exact h (by linarith) (by linarith)
  rcases le_or_gt a (71 / 560) with h | h
  · have hspan : b - a ≤ anchor - 2 * a := by
      rw [show t = anchor from ite_eq_left h] at hb
      linarith
    rcases two_band_quarter_low_types hl h (hlow h) hd hk hspan hw hc with
      ⟨_, _, ha, hwidth, hmass⟩ | ⟨hd', hk', ho⟩
    · have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
      rw [show 1 / 7 = b by linarith, ← ha, hzero, htop, hmass, sub_zero]
    · exact (hodd hd' hk' ho).elim
  · obtain ⟨hwin, hfloor, hupper⟩ := hhigh h
    have hspan : b - a ≤ quarterCutoff a - 2 * a := by
      rw [show t = quarterCutoff a from ite_eq_right h.not_ge] at hb
      linarith
    rcases two_band_quarter_high_types h hu hfloor hupper hd hk hspan hw hc with
      ⟨rfl, rfl, h₃, hcap⟩ | ⟨hd', hk', ho⟩
    · norm_num at hw
      exfalso
      apply two_band_quarter_unit hP hm h hupper hwin hw h₃ hcap
      intro L R hL hR
      have hf := hfill 3 (by decide) L R
      norm_num at hf
      exact (hf (by linarith) (by linarith)).mono fun _ hn z =>
        hn z (Subsingleton.elim _ _)
    · exact (hodd hd' hk' ho).elim

end Erdos361.Reciprocal
