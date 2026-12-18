module

public import Erdos361.UpperBound.Rows.Row26.G27DoubledSpecial

import Erdos361.UpperBound.Rows.Row26.G27ShortData
import Erdos361.UpperBound.Rows.Row26.G27ShortPowers
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The upper part of the short range on multiples of 4620

Up to `43/1000`, two doubled pairs and the fourth displaced window leave a translated Lev
donor through `s - 5a`. At larger scales the trimmed three-window comparison and the mixed
sixfold gate leave the same donor. The right cutoff range ends at `11/36`, where the
ordinary packing check also covers difference step eight. -/

@[expose] public section

open Filter

namespace Erdos361.G27

open Shared Certificates Certificates.LevBranches

private theorem short_five_of_box {lo hi rate : NQ}
    (hcheck : (g27ShortFive lo hi rate).extraOK = true)
    (hsteps : ∀ d ∈ List.range' 1 15, (g27ShortFive lo hi rate).stepOK d = true)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hlo : (1 / 25 : ℝ) ≤ lo.val) (ha₀ : (lo.val : ℝ) ≤ a) (ha₁ : a ≤ hi.val)
    (hau : a ≤ 43 / 1000) (hpair : WindowPairCapUpTo P a s)
    (hseven : windowMass P a (s - 4 * a) ≤ ((rate.val : ℝ) - 1) * a) : P s ≤ Row26.bound s := by
  have ha := hlo.trans ha₀
  have hfour := reverseWindowsUpTo hP.toIsProfile (by linarith : 0 ≤ a) (by linarith) hpair s 4
    le_rfl (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hfour
  norm_num at hfour
  rw [windowMass, show s - 4 * a - a = s - 5 * a by ring] at hseven
  have htop : (g27ShortFive lo hi rate).top s a = s - 5 * a := by
    norm_num [g27ShortFive, Box.top, val_nat, neg, SQ.val_negate, SQ.val_ofNat]
    exact (sub_eq_add_neg _ _).symm
  have h := T5b.levScore hcheck hsteps (by change 1 ≤ (24 + 1 : ℝ) * lo.val; linarith) rfl hP hD
    (by simpa [g27ShortFive, NQ.val_ofFrac] using hs₀) (by simpa [g27ShortFive, NQ.val_ofFrac] using hs₁)
    ha₀ ha₁ (by simp [g27ShortFive]) (by rw [htop]; linarith) (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [g27ShortFive, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row26.bound
  linarith

private theorem short_mixed_profile
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 43 / 1000 ≤ a) (ha₁ : a ≤ (4 * s - 1) / 5)
    (hpair : WindowPairCapUpTo P a s) (hex : Row26.bound s < P s) : P s ≤ Row26.bound s := by
  have hau : a ≤ 2 / 45 := by linarith
  have hD := hclass.mono fun _ hn => hn.1
  have h64 := short_mixed_six hP hclass hs₀ hs₁ ha₀ hau hex
  have h7 := short_seven_late hP hclass hs₀ hs₁ (by linarith) hau hex
  let δ := s - 1 / 4 - 5 * a / 4
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hthree := reverseWindowsUpTo hP.toIsProfile (by linarith : 0 ≤ a)
    (by linarith) hpair (s - δ) 3
    (by linarith) (by dsimp [δ]; linarith) (by dsimp [δ]; norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have htrim := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  have hrest := profile_monotone hP.toIsProfile (show s - δ - 3 * a ≤ s - 3 * a by linarith)
  simp only [windowMass, show s - 3 * a - a = s - 4 * a by ring,
    show s - 4 * a - a = s - 5 * a by ring] at h64 h7
  have hscore : P s ≤ 138 / 125 * a + δ + P (s - 5 * a) := by linarith
  have htop : g27ShortMixed.top s a = s - 5 * a := by
    norm_num [g27ShortMixed, Box.top, val_nat, neg, SQ.val_negate, SQ.val_ofNat]
    exact (sub_eq_add_neg _ _).symm
  have h := T5b.levScore g27ShortMixed_extra g27ShortMixed_steps
    (by norm_num [g27ShortMixed, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using hs₀)
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using hs₁)
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using ha₀)
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using hau)
    (by
      intro r hr b p
      simp only [g27ShortMixed, List.mem_singleton] at hr
      subst r
      rw [row_holds]
      norm_num [neg, SQ.val_ofNQ, SQ.val_negate, SQ.val_ofNat, NQ.val_ofFrac, val_nat]
      linarith)
    (by rw [htop]; linarith) (by simp [g27ShortMixed])
  rw [htop] at h
  norm_num [g27ShortMixed, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  dsimp [δ] at hscore
  unfold Row26.bound
  linarith

/-- The right short scales from `1/25` to the start of the order-thirteen shell. -/
theorem short_bound {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ScaledPrefixBound 4620 s (Row26.bound s) (1 / 25) ((4 * s - 1) / 5) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ hn => hn.1
  have hpair := thirteen_doubled thirteen_doubled_special hP hD ha₀ hs₀ hs₁ hex
  refine hex.not_ge ?_
  rcases le_total a (43 / 1050) with ha | ha
  · have h7 := short_seven_early hP hclass hs₀ hs₁ ha₀ ha hex
    exact short_five_of_box (lo := NQ.ofFrac 1 25) (hi := NQ.ofFrac 43 1050) (rate := NQ.ofFrac 29 25)
      g27ShortEarly_extra g27ShortEarly_steps hP hD hs₀ hs₁
      (by norm_num [NQ.val_ofFrac]) (by simpa [NQ.val_ofFrac] using ha₀)
      (by simpa [NQ.val_ofFrac] using ha) (by linarith) hpair
      (by norm_num [NQ.val_ofFrac]; exact h7)
  rcases le_total a (21 / 500) with ha' | ha'
  · have h7 := short_seven_middle hP hclass hs₀ hs₁ ha ha' hex
    exact short_five_of_box (lo := NQ.ofFrac 43 1050) (hi := NQ.ofFrac 21 500) (rate := NQ.ofFrac 23 20)
      g27ShortMiddle_extra g27ShortMiddle_steps hP hD hs₀ hs₁
      (by norm_num [NQ.val_ofFrac]) (by simpa [NQ.val_ofFrac] using ha)
      (by simpa [NQ.val_ofFrac] using ha') (by linarith) hpair
      (by norm_num [NQ.val_ofFrac]; exact h7)
  rcases le_total a (43 / 1000) with ha'' | ha''
  · have h7 := short_seven_late hP hclass hs₀ hs₁ ha' (by linarith) hex
    exact short_five_of_box (lo := NQ.ofFrac 21 500) (hi := NQ.ofFrac 43 1000) (rate := NQ.ofFrac 287 250)
      g27ShortLate_extra g27ShortLate_steps hP hD hs₀ hs₁
      (by norm_num [NQ.val_ofFrac]) (by simpa [NQ.val_ofFrac] using ha')
      (by simpa [NQ.val_ofFrac] using ha'') ha'' hpair
      (by norm_num [NQ.val_ofFrac]; exact h7)
  exact short_mixed_profile hP hclass hs₀ hs₁ ha'' ha₁ hpair hex

end Erdos361.G27
