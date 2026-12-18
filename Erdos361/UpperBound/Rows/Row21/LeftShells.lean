module

public import Erdos361.UpperBound.Rows.Row21.PrefixScores
import Erdos361.UpperBound.Anchors.A1.ShortPrefix
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.SevenFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The mixed shell, four-window shell, and shifted strip of Row 21 -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared

/-- A Row 21 excess implies the benchmark hypothesis of the pure sixfold gate. -/
theorem pureSix_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}
    (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1 / 55 ≤ a) (ha₁ : a ≤ 327 / 5000) (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hex : bound s < P s) (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a) :
    windowMass P a t ≤ (2 / 11 : ℝ) * a := by
  refine T5b.pureSixGate hP hclass ha₀ (by linarith) ?_ ht hbudget
  have hm := profile_monotone hP.toIsProfile (show s ≤ 43 / 140 by linarith)
  unfold bound at hex
  linarith

/-- Three reversed doubled windows, after the smallest trim that makes the pair budget hold. -/
theorem trimmedThree_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hs : s ≤ 7 / 23)
    (hd : WindowPairCapUpTo P a (7 / 23)) :
    P s ≤ (3 / 4) * a + max 0 (s - 1 / 4 - 5 * a / 4) + P (s - 3 * a) := by
  let δ := max 0 (s - 1 / 4 - 5 * a / 4)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : s - 1 / 4 - 5 * a / 4 ≤ δ := le_max_right _ _
  have h := reverseWindowsUpTo hP.toIsProfile ha (by norm_num : (0 : ℝ) ≤ 7 / 23) hd
    (s - δ) 3 (by linarith) (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at h
  push_cast at h
  have htop := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  have hbot := profile_monotone hP.toIsProfile (show s - δ - 3 * a ≤ s - 3 * a by linarith)
  change P s ≤ (3 / 4) * a + δ + P (s - 3 * a)
  linarith only [h, htop, hbot]

/-- The mixed sixth and seventh powers close the shell from `33/800` to `1/23`. -/
theorem mixedShell (hdouble : DoubledGate (11 / 500)) {s : ℝ} (hs₀ : 3 / 10 ≤ s)
    (hs₁ : s ≤ 7 / 23) : ScaledPrefixBound 420 s (bound s) (33 / 800) (1 / 23) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hdouble := hdouble U S P a s hP hclass (by linarith) (by linarith) hs₀ hs₁ hex
  have h7 : 3 / 55 < P (7 / 23) := by
    have hm := profile_monotone hP.toIsProfile hs₁
    unfold bound at hex
    linarith
  have hmix := T5b.mixedSixGate (t := s - 3 * a) (u := s - 4 * a) hP hclass ha₀ h7
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hseven := T5b.sevenFourthGate (t := s - 4 * a) hP hclass (by linarith) (by linarith) h7
    (by linarith) (by linarith) (by linarith)
  have hthree := trimmedThree_profile hP (by linarith) hs₁ hdouble
  have htail : windowMass P a (s - 3 * a) + windowMass P a (s - 4 * a) =
      P (s - 3 * a) - P (s - 5 * a) := by
    unfold windowMass
    rw [show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring]
    ring
  have hD : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => hn.1
  rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with htrim | htrim
  · rw [max_eq_left htrim] at hthree
    have hp := mixedFlat_prefix hP hD hs₀ hs₁ ha₀ ha₁
    linarith only [hmix, hseven, hthree, htail, hp, hex]
  · rw [max_eq_right htrim] at hthree
    have hp := mixedTrim_prefix hP hD hs₀ hs₁ ha₀ ha₁
    linarith only [hmix, hseven, hthree, htail, hp, hex]

/-- Three doubled windows and a sixth power close the four-window shell. -/
theorem fourWindowShell (hdouble : DoubledGate (11 / 500)) {s : ℝ} (hs₀ : 3 / 10 ≤ s)
    (hs₁ : s ≤ 7 / 23) : ScaledPrefixBound 420 s (bound s) (1 / 23) ((6 * s - 1) / 15) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hdouble := hdouble U S P a s hP hclass (by linarith) (by linarith) hs₀ hs₁ hex
  have h02 := hdouble s (s - 2 * a) (by linarith) hs₁ (by linarith) (by linarith) (by linarith)
  have h11 := hdouble (s - a) (s - a) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have h3 := pureSix_of_excess (t := s - 3 * a) hP hclass (by linarith) (by linarith) hs₀ hs₁ hex
    (by linarith) (by linarith)
  have hp := fourWindow_prefix hP (hclass.mono fun _ hn => hn.1) hs₀ hs₁ ha₀ (by linarith)
    (by linarith)
  simp only [windowMass] at h02 h11 h3
  rw [show s - a - a = s - 2 * a by ring] at h11
  rw [show s - 2 * a - a = s - 3 * a by ring] at h02
  rw [show s - 3 * a - a = s - 4 * a by ring] at h3
  linarith only [h02, h11, h3, hp, hex]

/-- A doubled strip and a pure sixth power reduce the high scales to a shifted donor cutoff. -/
theorem shiftedStrip (hdouble : DoubledGate (11 / 500)) {s : ℝ} (hs₀ : 3 / 10 ≤ s)
    (hs₁ : s ≤ 7 / 23) : ScaledPrefixBound 420 s (bound s) (min (8 / 125) (8 * bound s / 7))
      (327 / 5000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have ha : 24 / 385 ≤ a := by
    refine (le_min (by norm_num) ?_).trans ha₀
    unfold bound
    linarith
  let v := (1 + a) / 2 - s
  have hv₀ : 0 ≤ v := by dsimp [v]; linarith
  have hva : a ≤ v := by dsimp [v]; linarith
  have hvs : v ≤ s - a := by dsimp [v]; linarith
  have hd := hdouble U S P a s hP hclass (by linarith) ha₁ hs₀ hs₁ hex s v
    (by linarith) hs₁ hv₀ (by linarith) (by dsimp [v]; linarith)
  have hstrip := A1.strip (t := s - a) (u := v) hP hv₀ (by dsimp [v]; linarith)
  have hnonneg : 0 ≤ 1 - a - 4 * v := by dsimp [v]; linarith
  rw [max_eq_right hnonneg] at hstrip
  let t := min (v - a) ((1 + a) / 6)
  have ht₀ : 0 ≤ t := le_min (by linarith) (by linarith)
  have ht₁ : t ≤ v - a := min_le_left _ _
  have htb : t ≤ (1 + a) / 6 := min_le_right _ _
  have hsix := pureSix_of_excess (t := t) hP hclass (by linarith) ha₁ hs₀ hs₁ hex ht₀ (by linarith)
  have hupper := profile_sub_le hP.toIsProfile ht₁
  have hlower := profile_monotone hP.toIsProfile (show t - a ≤ v - a - a by linarith)
  have htrim : v - a - t ≤ max 0 (s - 2 * a - (1 + a) / 6) := by
    dsimp only [t]
    rcases le_total (v - a) ((1 + a) / 6) with h | h
    · rw [min_eq_left h, sub_self]
      exact le_max_left _ _
    · rw [min_eq_right h]
      exact (show v - a - (1 + a) / 6 ≤ s - 2 * a - (1 + a) / 6 by linarith).trans
        (le_max_right _ _)
  have htop : v - a - a = 1 / 2 - s - (3 / 2) * a := by dsimp [v]; ring
  rw [htop] at hlower
  simp only [windowMass] at hd hsix
  have hscore : P s ≤ s - 1 / 4 - 3 * a / 44 + max 0 (s - 2 * a - (1 + a) / 6) +
      P (1 / 2 - s - (3 / 2) * a) := by
    have hv : (v : ℝ) = (1 + a) / 2 - s := rfl
    linarith only [hd, hstrip, hsix, hupper, hlower, htrim, hv]
  have hD : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => hn.1
  rcases le_total (8 / 125 : ℝ) (8 * bound s / 7) with hbranch | hbranch
  · rw [min_eq_left hbranch] at ha₀
    rcases le_total (s - 2 * a - (1 + a) / 6) 0 with h | h
    · rw [max_eq_left h] at hscore
      exact hex.not_ge (hscore.trans (by simpa using shiftedHighFlat_prefix hP hD hs₀ hs₁ ha₀ ha₁))
    · rw [max_eq_right h] at hscore
      exact hex.not_ge (hscore.trans (shiftedHighTrim_prefix hP hD hs₀ hs₁ ha₀ ha₁))
  · rw [min_eq_right hbranch] at ha₀
    have hclip : (32 / 77) * s - a ≤ 24 / 385 := by unfold bound at ha₀; linarith
    rcases le_total (s - 2 * a - (1 + a) / 6) 0 with h | h
    · rw [max_eq_left h] at hscore
      exact hex.not_ge (hscore.trans (by simpa using shiftedLowFlat_prefix hP hD hs₀ hs₁ ha ha₁ hclip))
    · rw [max_eq_right h] at hscore
      exact hex.not_ge (hscore.trans (shiftedLowTrim_prefix hP hD hs₀ hs₁ ha ha₁ hclip))

end Erdos361.Row21
