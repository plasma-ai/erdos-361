module

public import Erdos361.UpperBound.Rows.Row21.DoubledGate
public import Erdos361.UpperBound.Rows.Row21.RightPrefixScores
public import Erdos361.UpperBound.Rows.Row21.RightSeven
import Erdos361.UpperBound.Rows.Row21.TripledGate
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The short window arrangements at right cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared

private theorem pureSix_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : s / 11 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hex : bound s < P s) (ht : 0 ≤ t) (hb : 6 * t ≤ 1 + a) :
    windowMass P a t ≤ (2 / 11 : ℝ) * a := by
  have hm := profile_monotone hP.toIsProfile hs₁
  unfold bound at hex
  exact T5b.pureSixGate hP hclass (by linarith) (by linarith) (by linarith) ht hb

/-- The right tenth wedge uses three doubled pairs and two sixfold windows below the reverse
threshold, followed by the trimmed tripled arrangement. -/
theorem rightTen {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (bound s) (s / 11) (s / 10) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have ha : 0 < a := by linarith
  have hD := hclass.mono fun _ h => h.1
  rcases le_total a ((210 * s - 37) / 940) with hU | hU
  · have hd := rightDoubledGate hP hD hs₀ hs₁ ha₀ (by linarith) hex
    have h04 := hd s (s - 4 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
    have h13 := hd (s - a) (s - 3 * a) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have h22 := hd (s - 2 * a) (s - 2 * a) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have h5 := pureSix_right (t := s - 5 * a) hP hclass hs₀ hs₁ ha₀ (by linarith) hex
      (by linarith) (by linarith)
    have h6 := pureSix_right (t := s - 6 * a) hP hclass hs₀ hs₁ ha₀ (by linarith) hex
      (by linarith) (by linarith)
    have hs := sum_windowMass_range P a s 7
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    have hp := tenthRight_prefix hP hD hs₀ hs₁ (by linarith) (by linarith) ha₁ (by linarith)
    linarith only [h04, h13, h22, h5, h6, hs, hp, hex]
  · have htrip : TripledGateOn s (s / 11) (s / 10) :=
      tripledGate (by linarith) hs₁ (by linarith) (by linarith)
    have h := trimmed_profile_le hP ha (by linarith) (by linarith) fun t u ht htu hu hb hsum =>
      htrip U S P a hP hclass ha₀ ha₁ hex t u ht htu hu hb (Or.inl hsum)
    have hK₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have h10 : 10 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith)
    have hKa := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ ⌊s / a⌋₊ by exact_mod_cast h10) ha.le
    unfold bound at hex
    rcases le_total ((2 * s - (⌊s / a⌋₊ - 1) * a - (1 + a) / 3) / 2) 0 with hD | hD
    · rw [max_eq_left hD] at h
      linarith only [h, hK₀, hs₀, hex]
    · rw [max_eq_right hD] at h
      linarith only [h, hKa, hU, hex]

private theorem trimmedFour_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (hd : WindowPairCapUpTo P a s) :
    P s ≤ a + max 0 (s - 1 / 4 - 7 * a / 4) + P (s - 4 * a) := by
  let δ := max 0 (s - 1 / 4 - 7 * a / 4)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : s - 1 / 4 - 7 * a / 4 ≤ δ := le_max_right _ _
  have h := reverseWindowsUpTo hP.toIsProfile ha (by linarith : 0 ≤ s) hd (s - δ) 4
    (by linarith) (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at h
  norm_num at h
  have htop := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  have hbot := profile_monotone hP.toIsProfile (show s - δ - 4 * a ≤ s - 4 * a by linarith)
  change P s ≤ a + δ + P (s - 4 * a)
  linarith only [h, htop, hbot]

/-- The ninth wedge uses a reverse tripled pairing for small scales and a short donor above it. -/
theorem rightNine {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (bound s) (s / 10) ((6 * s - 1) / 25) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have ha : 0 < a := by linarith
  have hD := hclass.mono fun _ h => h.1
  have hd := rightDoubledGate hP hD hs₀ hs₁ (by linarith) (by linarith) hex
  have htrip : TripledGateOn s (s / 10) ((6 * s - 1) / 25) :=
    tripledGate (by linarith) hs₁ (by linarith) (by linarith)
  have hgate := htrip U S P a hP hclass ha₀ ha₁ hex
  let z (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  have hpairs (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ i) (hij : i + j = 9) :
      z i + z j ≤ 4 / 11 * a := by
    have hi' : (i : ℝ) ≤ 8 := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ i := by exact_mod_cast hj
    have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hij' : (i : ℝ) + j = 9 := by exact_mod_cast hij
    exact hgate _ _ (by nlinarith [mul_le_mul_of_nonneg_right hi' ha.le])
      (by nlinarith [mul_le_mul_of_nonneg_right hj' ha.le])
      (by nlinarith [mul_nonneg hj₀ ha.le])
      (by nlinarith [congrArg (fun x : ℝ => x * a) hij'])
      (Or.inr (by linarith))
  have h54 := hpairs 5 4 (by decide) (by decide) (by decide)
  rcases le_total a (22 * bound s / 39) with hsmall | hsmall
  · have h04 : z 0 + z 4 ≤ a / 2 := by
      simpa [z] using hd s (s - 4 * a) (by linarith) le_rfl
        (by linarith) (by linarith) (by linarith)
    have h81 := hpairs 8 1 (by decide) (by decide) (by decide)
    have h72 := hpairs 7 2 (by decide) (by decide) (by decide)
    have h63 := hpairs 6 3 (by decide) (by decide) (by decide)
    have hnest : z 5 ≤ z 4 := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
      (leastPositive_actualPeriod hP ha)).1 (by norm_num; linarith)
    have hs : ∑ i ∈ Finset.range 9, z i = P s :=
      (windowTelescoping hP s 9 (by norm_num; linarith)).symm
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    linarith only [h04, h81, h72, h63, h54, hnest, hs, hsmall, hex]
  · have hfour := trimmedFour_profile hP ha.le hs₀ hs₁ hd
    have htail : z 5 + z 4 = P (s - 4 * a) - P (s - 6 * a) := by
      norm_num [z, windowMass]
      rw [show s - 4 * a - a = s - 5 * a by ring, show s - 5 * a - a = s - 6 * a by ring]
      ring
    unfold bound at hsmall
    rcases le_total (s - 1 / 4 - 7 * a / 4) 0 with hr | hr
    · rw [max_eq_left hr] at hfour
      have hp := ninthRight_prefix hP hD hs₀ hs₁ (by linarith) (by linarith)
        (by linarith) (by linarith)
      linarith only [hfour, h54, htail, hp, hex]
    · rw [max_eq_right hr] at hfour
      have hp := ninthTrimRight_prefix hP hD hs₀ hs₁ (by linarith) (by linarith)
        (by linarith) (by linarith)
      linarith only [hfour, h54, htail, hp, hex]

/-- Four doubled windows and one pure sixth power close the scales through `41/1000`. -/
theorem rightSixWindows {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (bound s) ((6 * s - 1) / 25) (41 / 1000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ h => h.1
  have ha : s / 11 ≤ a := by linarith
  have hd := rightDoubledGate hP hD hs₀ hs₁ ha (by linarith) hex
  have hfour := trimmedFour_profile hP (by linarith) hs₀ hs₁ hd
  rw [max_eq_left (by linarith : s - 1 / 4 - 7 * a / 4 ≤ 0)] at hfour
  have hsix := pureSix_right (t := s - 4 * a) hP hclass hs₀ hs₁ ha (by linarith) hex
    (by linarith) (by linarith)
  unfold windowMass at hsix
  rw [show s - 4 * a - a = s - 5 * a by ring] at hsix
  have hp := sixRight_prefix hP hD hs₀ hs₁ (by linarith) ha₁ (by linarith) (by linarith)
  linarith only [hfour, hsix, hp, hex]

private theorem sevenTrim_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s c : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hc₀ : 4 * a ≤ c) (hc₁ : c ≤ s) (hdouble : 4 * c - 5 * a ≤ 1)
    (hsix : 6 * (c - 3 * a) ≤ 1 + a) (hex : bound s < P s) (hd : WindowPairCapUpTo P a s) :
    P s ≤ (3 / 4 + 2 / 11 + 1 / 6) * a + (s - c) + P (c - 5 * a) := by
  have hthree := reverseWindowsUpTo hP.toIsProfile (by linarith : 0 ≤ a) (by linarith : 0 ≤ s)
    hd c 3 hc₁ (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have h6 := pureSix_right (t := c - 3 * a) hP hclass hs₀ hs₁ (by linarith) ha₁ hex
    (by linarith) hsix
  have h7 := rightSevenGate (t := c - 4 * a) hP hclass hs₀ hs₁ ha₀ ha₁ hex
    (by linarith) (by linarith) (by linarith)
  have hstrip := profile_sub_le hP.toIsProfile hc₁
  unfold windowMass at h6 h7
  rw [show c - 3 * a - a = c - 4 * a by ring] at h6
  rw [show c - 4 * a - a = c - 5 * a by ring] at h7
  linarith only [hthree, h6, h7, hstrip]

/-- The pure seventh power covers the scales before the four-window shell. Above
`433/10000`, the common cutoff for the five windows is set by the sixth power or the doubled
pair budget. -/
theorem rightSevenWindows {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (bound s) (41 / 1000) ((4 * s - 1) / 5) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ h => h.1
  have ha : a ≤ 327 / 5000 := by linarith
  have hd := rightDoubledGate hP hD hs₀ hs₁ (by linarith) ha hex
  rcases le_total a (433 / 10000) with hs | hs
  · have hfour := trimmedFour_profile hP (by linarith) hs₀ hs₁ hd
    rw [max_eq_left (by linarith : s - 1 / 4 - 7 * a / 4 ≤ 0)] at hfour
    have h7 := rightSevenGate (t := s - 4 * a) hP hclass hs₀ hs₁ ha₀ ha hex (by linarith)
      (by linarith) (by linarith)
    unfold windowMass at h7
    rw [show s - 4 * a - a = s - 5 * a by ring] at h7
    have hp := sevenRight_prefix hP hD hs₀ hs₁ ha₀ hs (by linarith)
    linarith only [hfour, h7, hp, hex]
  rcases le_total a (1 / 23) with ht | ht
  · have h := sevenTrim_profile (c := 1 / 6 + 19 * a / 6) hP hclass hs₀ hs₁ ha₀ ha
      (by linarith) (by linarith) (by linarith) (by linarith) hex hd
    rw [show 1 / 6 + 19 * a / 6 - 5 * a = 1 / 6 - 11 * a / 6 by ring] at h
    have hp := sevenSixTrimRight_prefix hP hD hs₀ hs₁ hs ht (by linarith)
    linarith only [h, hp, hex]
  · have h := sevenTrim_profile (c := 1 / 4 + 5 * a / 4) hP hclass hs₀ hs₁ ha₀ ha
      (by linarith) (by linarith) (by linarith) (by linarith) hex hd
    rw [show 1 / 4 + 5 * a / 4 - 5 * a = 1 / 4 - 15 * a / 4 by ring] at h
    have hp := sevenDoubleTrimRight_prefix hP hD hs₀ hs₁ ht (by linarith) (by linarith)
    linarith only [h, hp, hex]

/-- The ninth wedge, sixfold window and sevenfold window cover the short right scales. -/
theorem rightWindows {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (bound s) (s / 10) ((4 * s - 1) / 5) := by
  refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
  rcases le_total a ((6 * s - 1) / 25) with h | h
  · exact ⟨_, _, ha₀, h, rightNine hs₀ hs₁⟩
  rcases le_total a (41 / 1000) with h' | h'
  · exact ⟨_, _, h, h', rightSixWindows hs₀ hs₁⟩
  · exact ⟨_, _, h', ha₁, rightSevenWindows hs₀ hs₁⟩

/-- The right shell from the first three doubled windows to the growth bridge. -/
theorem rightFourWindow {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (bound s) ((4 * s - 1) / 5) ((6 * s - 1) / 15) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ h => h.1
  have ha : s / 11 ≤ a := by linarith
  have ha' : a ≤ 327 / 5000 := by linarith
  have hd := rightDoubledGate hP hD hs₀ hs₁ ha ha' hex
  have h02 := hd s (s - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hd (s - a) (s - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h3 := pureSix_right (t := s - 3 * a) hP hclass hs₀ hs₁ ha ha' hex
    (by linarith) (by linarith)
  have hs := sum_windowMass_range P a s 4
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have hp := fourWindowRight_prefix hP hD hs₀ hs₁ (by linarith) (by linarith) ha₁ ha₀
  linarith only [h02, h11, h3, hs, hp, hex]

end Erdos361.Row21
