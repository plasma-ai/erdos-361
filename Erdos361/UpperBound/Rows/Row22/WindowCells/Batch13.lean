module

public import Erdos361.UpperBound.Rows.Row22.Assembly
import Erdos361.Certificates.Row22Windows.Cost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row22.PrimeReceiver
import Erdos361.UpperBound.Rows.Row22.WindowInterpolation
import Erdos361.UpperBound.Rows.Row22.WindowRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Moving window comparisons -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared Certificates Certificates.Row22Windows

set_option maxHeartbeats 8000000 in
theorem windowCell065 : Range (21 / 2000) (43 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (87 / 400) + 0 * s + (63 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (159 / 56000) 0 := by
    have he : s - τ = (-87 / 400) + 1 * s + (-63 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-87 / 400) 1 (-63 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : max 0 ((t 35) - a) ≤ rectangleMix θ η (39 / 8000) 0 (39 / 8000) 0 := by
    have he : (t 35) - a = (87 / 400) + 0 * s + (-81 / 4) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-81 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : P (t 35) - P (t 36) ≤ max 0 ((t 35) - a) := by
    have h := windowPrefix_le_site (t := (t 35)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 35) - a)
    have hw : windowMass P a (t 35) ≤ max 0 ((t 35) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc2 : windowLev s (t 29) ≤ rectangleMix θ η (593 / 104000) (1469 / 280000) (593 / 104000) (1469 / 280000) := by
    have he : t 29 = (87 / 400) + 0 * s + (-53 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-53 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨627, 7999⟩) (B := ⟨593, 103999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1201, 15999⟩) (B := ⟨1469, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨627, 7999⟩) (B := ⟨593, 103999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1201, 15999⟩) (B := ⟨1469, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 29) ≤ windowLev s (t 29) := by
    exact profile_le_windowLev (t := t 29) hP h420 hs₁ hs₂ ha.le hex
  have hr3 : (P (t 0) - P (t 5)) + (P (t 24) - P (t 29)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 5) - P (t 10)) + (P (t 19) - P (t 24)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 5) - P (t 12)) + (P (t 17) - P (t 24)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 5 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 10) - P (t 17)) + (P (t 12) - P (t 19)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 10 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus35 : P (t 36) ≤ P (t 35) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 35 ≤ 36))
  have hcost : 1 * (max 0 (s - τ)) +
      (19627 / 106470) * (max 0 ((t 35) - a)) +
      1 * (windowLev s (t 29)) +
      (29 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (19627 / 106470) * (max 0 ((t 35) - a)) +
        1 * (windowLev s (t 29)) +
        (29 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 (159 / 56000) 0) +
        (19627 / 106470) * (rectangleMix θ η (39 / 8000) 0 (39 / 8000) 0) +
        1 * (rectangleMix θ η (593 / 104000) (1469 / 280000) (593 / 104000) (1469 / 280000)) +
        (29 / 4) * a := by
          linarith only [hc0, hc1, hc2]
      _ = rectangleMix θ η (138979 / 1680000) (46583 / 560000) (143749 / 1680000) (46583 / 560000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (19627 / 106470) * hr1 +
    1 * hr2 +
    1 * hr3 +
    (1 / 2) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (19627 / 106470) * hsurplus35 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell066 : Range (43 / 4000) (11 / 1000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (47 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (137 / 48000) 0 (1053 / 112000) (181 / 28000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-47 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-47 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 27) ≤ rectangleMix θ η (2131 / 312000) (2277 / 364000) (2131 / 312000) (2277 / 364000) := by
    have he : t 27 = (1 / 4) + 0 * s + (-61 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-61 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1377, 15999⟩) (B := ⟨2131, 311999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨329, 3999⟩) (B := ⟨2277, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1377, 15999⟩) (B := ⟨2131, 311999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨329, 3999⟩) (B := ⟨2277, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 27) ≤ windowLev s (t 27) := by
    exact profile_le_windowLev (t := t 27) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 28) ≤ rectangleMix θ η (887 / 168000) (91 / 19200) (887 / 168000) (91 / 19200) := by
    have he : t 28 = (1 / 4) + 0 * s + (-65 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-65 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨241, 3199⟩) (B := ⟨887, 167999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨57, 799⟩) (B := ⟨91, 19199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨241, 3199⟩) (B := ⟨887, 167999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨57, 799⟩) (B := ⟨91, 19199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 28) ≤ windowLev s (t 28) := by
    exact profile_le_windowLev (t := t 28) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 27) - P (t 28)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 27)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 27) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 6)) + (P (t 21) - P (t 27)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 0 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr6 : (P (t 0) - P (t 7)) + (P (t 20) - P (t 27)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 6) - P (t 13)) + (P (t 14) - P (t 21)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 6 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 7) - P (t 14)) + (P (t 13) - P (t 20)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 7 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (200 / 543) * (max 0 (s - τ)) +
      (200 / 543) * (windowLev s (t 27)) +
      (343 / 543) * (windowLev s (t 28)) +
      (200197 / 28236) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (200 / 543) * (max 0 (s - τ)) +
        (200 / 543) * (windowLev s (t 27)) +
        (343 / 543) * (windowLev s (t 28)) +
        (200197 / 28236) * a ≤
        (200 / 543) * (rectangleMix θ η (137 / 48000) 0 (1053 / 112000) (181 / 28000)) +
        (200 / 543) * (rectangleMix θ η (2131 / 312000) (2277 / 364000) (2131 / 312000) (2277 / 364000)) +
        (343 / 543) * (rectangleMix θ η (887 / 168000) (91 / 19200) (887 / 168000) (91 / 19200)) +
        (200197 / 28236) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (3129339 / 37648000) (30391967 / 364896000) (202868357 / 2371824000) (31260767 / 364896000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (200 / 543) * hr0 +
    (343 / 543) * hr1 +
    (200 / 543) * hr2 +
    (343 / 543) * hr3 +
    (343 / 543) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell067 : Range (11 / 1000) (89 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (49 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (27 / 28000) 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-49 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-49 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 28) ≤ rectangleMix θ η (383 / 70000) (2917 / 560000) (383 / 70000) (2917 / 560000) := by
    have he : t 28 = (1 / 4) + 0 * s + (-63 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-63 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨307, 3999⟩) (B := ⟨383, 69999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2393, 31999⟩) (B := ⟨2917, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨307, 3999⟩) (B := ⟨383, 69999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2393, 31999⟩) (B := ⟨2917, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 28) ≤ windowLev s (t 28) := by
    exact profile_le_windowLev (t := t 28) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 5)) + (P (t 23) - P (t 28)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 5) - P (t 10)) + (P (t 18) - P (t 23)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 5) - P (t 11)) + (P (t 17) - P (t 23)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 5 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr5 : (P (t 10) - P (t 17)) + (P (t 11) - P (t 18)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 10 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (5029 / 1620) * (max 0 (s - τ)) +
      1 * (windowLev s (t 28)) +
      7 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (5029 / 1620) * (max 0 (s - τ)) +
        1 * (windowLev s (t 28)) +
        7 * a ≤
        (5029 / 1620) * (rectangleMix θ η 0 0 (27 / 28000) 0) +
        1 * (rectangleMix θ η (383 / 70000) (2917 / 560000) (383 / 70000) (2917 / 560000)) +
        7 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (5773 / 70000) (46527 / 560000) (143581 / 1680000) (46527 / 560000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (5029 / 1620) * hr0 +
    1 * hr1 +
    1 * hr2 +
    (1 / 2) * hr3 +
    (1 / 2) * hr4 +
    (1 / 2) * hr5 +
    (3409 / 1620) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell068 : Range (89 / 8000) (9 / 800) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (87 / 400) + 0 * s + (57 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (301 / 96000) (13 / 9600) (2169 / 224000) (177 / 22400) := by
    have he : s - τ = (-87 / 400) + 1 * s + (-57 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-87 / 400) 1 (-57 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 26) ≤ rectangleMix θ η (4331 / 624000) (419 / 62400) (4331 / 624000) (419 / 62400) := by
    have he : t 26 = (87 / 400) + 0 * s + (-47 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-47 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2777, 31999⟩) (B := ⟨4331, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨273, 3199⟩) (B := ⟨419, 62399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2777, 31999⟩) (B := ⟨4331, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨273, 3199⟩) (B := ⟨419, 62399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 26) ≤ windowLev s (t 26) := by
    exact profile_le_windowLev (t := t 26) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 27) ≤ rectangleMix θ η (8947 / 1680000) (859 / 168000) (8947 / 1680000) (859 / 168000) := by
    have he : t 27 = (87 / 400) + 0 * s + (-51 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-51 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2421, 31999⟩) (B := ⟨8947, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨237, 3199⟩) (B := ⟨859, 167999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2421, 31999⟩) (B := ⟨8947, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨237, 3199⟩) (B := ⟨859, 167999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 27) ≤ windowLev s (t 27) := by
    exact profile_le_windowLev (t := t 27) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 26) - P (t 27)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 26)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 26) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 5)) + (P (t 21) - P (t 26)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 5) - P (t 10)) + (P (t 16) - P (t 21)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 10) - P (t 15)) + (P (t 11) - P (t 16)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 10 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 5) - P (t 11)) + (P (t 15) - P (t 21)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 5 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hcost : (4 / 11) * (max 0 (s - τ)) +
      (4 / 11) * (windowLev s (t 26)) +
      (7 / 11) * (windowLev s (t 27)) +
      (1957 / 286) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (4 / 11) * (max 0 (s - τ)) +
        (4 / 11) * (windowLev s (t 26)) +
        (7 / 11) * (windowLev s (t 27)) +
        (1957 / 286) * a ≤
        (4 / 11) * (rectangleMix θ η (301 / 96000) (13 / 9600) (2169 / 224000) (177 / 22400)) +
        (4 / 11) * (rectangleMix θ η (4331 / 624000) (419 / 62400) (4331 / 624000) (419 / 62400)) +
        (7 / 11) * (rectangleMix θ η (8947 / 1680000) (859 / 168000) (8947 / 1680000) (859 / 168000)) +
        (1957 / 286) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (7434 / 89375) (11893 / 143000) (642331 / 7507500) (256903 / 3003000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (4 / 11) * hr0 +
    (7 / 11) * hr1 +
    (4 / 11) * hr2 +
    (7 / 11) * hr3 +
    (7 / 11) * hr4 +
    1 * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell069 : Range (9 / 800) (23 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (47 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (79 / 22400) (33 / 56000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-47 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-47 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 27) ≤ rectangleMix θ η (1663 / 291200) (2179 / 420000) (1663 / 291200) (2179 / 420000) := by
    have he : t 27 = (1 / 4) + 0 * s + (-61 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-61 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨251, 3199⟩) (B := ⟨1663, 291199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨597, 7999⟩) (B := ⟨2179, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨251, 3199⟩) (B := ⟨1663, 291199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨597, 7999⟩) (B := ⟨2179, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 27) ≤ windowLev s (t 27) := by
    exact profile_le_windowLev (t := t 27) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 6) - P (t 11)) + (P (t 16) - P (t 21)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 6 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 11) - P (t 16)) + (P (t 11) - P (t 16)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 11 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 0) - P (t 6)) + (P (t 21) - P (t 27)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 0 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 27)) +
      (27 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 27)) +
        (27 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 (79 / 22400) (33 / 56000)) +
        1 * (rectangleMix θ η (1663 / 291200) (2179 / 420000) (1663 / 291200) (2179 / 420000)) +
        (27 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (743 / 9100) (69563 / 840000) (24803 / 291200) (35029 / 420000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    (1 / 2) * hr3 +
    1 * hr4 + hcost

theorem windowBatch13 : Range (21 / 2000) (23 / 2000) :=
  (Range.join
    (Range.join
      windowCell065
      windowCell066)
    (Range.join
      windowCell067
      (Range.join
        windowCell068
        windowCell069)))

end Erdos361.Row22
