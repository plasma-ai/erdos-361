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
theorem windowCell025 : Range (1 / 200) (41 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (105 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1 / 224) (53 / 44800) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-105 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-105 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 60) ≤ rectangleMix θ η (89 / 14560) (3209 / 582400) (89 / 14560) (3209 / 582400) := by
    have he : t 60 = (1 / 4) + 0 * s + (-135 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-135 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨13, 159⟩) (B := ⟨89, 14559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨493, 6399⟩) (B := ⟨3209, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨13, 159⟩) (B := ⟨89, 14559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨493, 6399⟩) (B := ⟨3209, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 60) ≤ windowLev s (t 60) := by
    exact profile_le_windowLev (t := t 60) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 61) ≤ rectangleMix θ η (227 / 42000) (8107 / 1680000) (227 / 42000) (8107 / 1680000) := by
    have he : t 61 = (1 / 4) + 0 * s + (-139 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-139 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨61, 799⟩) (B := ⟨227, 41999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2301, 31999⟩) (B := ⟨8107, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨61, 799⟩) (B := ⟨227, 41999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2301, 31999⟩) (B := ⟨8107, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 61) ≤ windowLev s (t 61) := by
    exact profile_le_windowLev (t := t 61) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 60) - P (t 61)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 60)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 60) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 15)) + (P (t 45) - P (t 60)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 0 45 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 15) - P (t 30)) + (P (t 30) - P (t 45)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 15 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (449823469 / 547260191) * (max 0 (s - τ)) +
      (449823469 / 547260191) * (windowLev s (t 60)) +
      (97436722 / 547260191) * (windowLev s (t 61)) +
      (107397794299 / 7114382483) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (449823469 / 547260191) * (max 0 (s - τ)) +
        (449823469 / 547260191) * (windowLev s (t 60)) +
        (97436722 / 547260191) * (windowLev s (t 61)) +
        (107397794299 / 7114382483) * a ≤
        (449823469 / 547260191) * (rectangleMix θ η 0 0 (1 / 224) (53 / 44800)) +
        (449823469 / 547260191) * (rectangleMix θ η (89 / 14560) (3209 / 582400) (89 / 14560) (3209 / 582400)) +
        (97436722 / 547260191) * (rectangleMix θ η (227 / 42000) (8107 / 1680000) (227 / 42000) (8107 / 1680000)) +
        (107397794299 / 7114382483) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (6954959542057 / 85372589796000) (1978189188366959 / 23904325142880000) (25438803102887 / 298804064286000) (1000716908063767 / 11952162571440000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (449823469 / 547260191) * hr0 +
    (97436722 / 547260191) * hr1 +
    (449823469 / 547260191) * hr2 +
    (97436722 / 547260191) * hr3 +
    (97436722 / 547260191) * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell026 : Range (41 / 8000) (21 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (103 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (839 / 224000) (59 / 112000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-103 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-103 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 59) ≤ rectangleMix θ η (17111 / 2912000) (1483 / 280000) (17111 / 2912000) (1483 / 280000) := by
    have he : t 59 = (1 / 4) + 0 * s + (-133 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-133 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2547, 31999⟩) (B := ⟨17111, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1207, 15999⟩) (B := ⟨1483, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2547, 31999⟩) (B := ⟨17111, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1207, 15999⟩) (B := ⟨1483, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 59) ≤ windowLev s (t 59) := by
    exact profile_le_windowLev (t := t 59) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 60) ≤ rectangleMix θ η (8681 / 1680000) (1769 / 384000) (8681 / 1680000) (1769 / 384000) := by
    have he : t 60 = (1 / 4) + 0 * s + (-137 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-137 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2383, 31999⟩) (B := ⟨8681, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1123, 15999⟩) (B := ⟨1769, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2383, 31999⟩) (B := ⟨8681, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1123, 15999⟩) (B := ⟨1769, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 60) ≤ windowLev s (t 60) := by
    exact profile_le_windowLev (t := t 60) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 59) - P (t 60)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 59)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 59) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 14)) + (P (t 45) - P (t 59)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 0 45 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr6 : (P (t 0) - P (t 15)) + (P (t 44) - P (t 59)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 0 44 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 14) - P (t 29)) + (P (t 30) - P (t 45)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 14 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 15) - P (t 30)) + (P (t 29) - P (t 44)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 15 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (578715103 / 594291398) * (max 0 (s - τ)) +
      (578715103 / 594291398) * (windowLev s (t 59)) +
      (15576295 / 594291398) * (windowLev s (t 60)) +
      (228128819263 / 15451576348) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (578715103 / 594291398) * (max 0 (s - τ)) +
        (578715103 / 594291398) * (windowLev s (t 59)) +
        (15576295 / 594291398) * (windowLev s (t 60)) +
        (228128819263 / 15451576348) * a ≤
        (578715103 / 594291398) * (rectangleMix θ η 0 0 (839 / 224000) (59 / 112000)) +
        (578715103 / 594291398) * (rectangleMix θ η (17111 / 2912000) (1483 / 280000) (17111 / 2912000) (1483 / 280000)) +
        (15576295 / 594291398) * (rectangleMix θ η (8681 / 1680000) (1769 / 384000) (8681 / 1680000) (1769 / 384000)) +
        (228128819263 / 15451576348) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (423248141801039 / 5191729652928000) (8596460352158041 / 103834593058560000) (221092139343151 / 2595864826464000) (8649725290238161 / 103834593058560000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (578715103 / 594291398) * hr0 +
    (15576295 / 594291398) * hr1 +
    (578715103 / 594291398) * hr2 +
    (15576295 / 594291398) * hr3 +
    (15576295 / 594291398) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell027 : Range (21 / 4000) (43 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (101 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (353 / 112000) 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-101 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-101 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : max 0 ((t 71) - a) ≤ rectangleMix θ η (73 / 16000) 0 (73 / 16000) 0 := by
    have he : (t 71) - a = (1 / 4) + 0 * s + (-187 / 4) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-187 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : P (t 71) - P (t 72) ≤ max 0 ((t 71) - a) := by
    have h := windowPrefix_le_site (t := (t 71)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 71) - a)
    have hw : windowMass P a (t 71) ≤ max 0 ((t 71) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc2 : windowLev s (t 58) ≤ rectangleMix θ η (8237 / 1456000) (8569 / 1680000) (8237 / 1456000) (8569 / 1680000) := by
    have he : t 58 = (1 / 4) + 0 * s + (-131 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-131 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1249, 15999⟩) (B := ⟨8237, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2367, 31999⟩) (B := ⟨8569, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1249, 15999⟩) (B := ⟨8237, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2367, 31999⟩) (B := ⟨8569, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 58) ≤ windowLev s (t 58) := by
    exact profile_le_windowLev (t := t 58) hP h420 hs₁ hs₂ ha.le hex
  have hr3 : (P (t 15) - P (t 29)) + (P (t 29) - P (t 43)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 15 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr4 : (P (t 0) - P (t 15)) + (P (t 43) - P (t 58)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 0 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus71 : P (t 72) ≤ P (t 71) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 71 ≤ 72))
  have hcost : 1 * (max 0 (s - τ)) +
      (10592 / 99645) * (max 0 ((t 71) - a)) +
      1 * (windowLev s (t 58)) +
      (29 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (10592 / 99645) * (max 0 ((t 71) - a)) +
        1 * (windowLev s (t 58)) +
        (29 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 (353 / 112000) 0) +
        (10592 / 99645) * (rectangleMix θ η (73 / 16000) 0 (73 / 16000) 0) +
        1 * (rectangleMix θ η (8237 / 1456000) (8569 / 1680000) (8237 / 1456000) (8569 / 1680000)) +
        (29 / 2) * a := by
          linarith only [hc0, hc1, hc2]
      _ = rectangleMix θ η (138209 / 1680000) (8719 / 105000) (8969 / 105000) (8719 / 105000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (10592 / 99645) * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    (10592 / 99645) * hsurplus71 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell028 : Range (43 / 8000) (11 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (97 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1203 / 224000) (131 / 56000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-97 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-97 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 56) ≤ rectangleMix θ η (17007 / 2912000) (2221 / 420000) (17007 / 2912000) (2221 / 420000) := by
    have he : t 56 = (1 / 4) + 0 * s + (-127 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-127 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2539, 31999⟩) (B := ⟨17007, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨603, 7999⟩) (B := ⟨2221, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2539, 31999⟩) (B := ⟨17007, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨603, 7999⟩) (B := ⟨2221, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 56) ≤ windowLev s (t 56) := by
    exact profile_le_windowLev (t := t 56) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 57) ≤ rectangleMix θ η (8569 / 1680000) (877 / 192000) (8569 / 1680000) (877 / 192000) := by
    have he : t 57 = (1 / 4) + 0 * s + (-131 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-131 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2367, 31999⟩) (B := ⟨8569, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨559, 7999⟩) (B := ⟨877, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2367, 31999⟩) (B := ⟨8569, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨559, 7999⟩) (B := ⟨877, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 57) ≤ windowLev s (t 57) := by
    exact profile_le_windowLev (t := t 57) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 56) - P (t 57)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 56)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 56) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 15) - P (t 27)) + (P (t 29) - P (t 41)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 15 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr6 : (P (t 0) - P (t 14)) + (P (t 42) - P (t 56)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 0 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr7 : (P (t 0) - P (t 15)) + (P (t 41) - P (t 56)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 0 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 14) - P (t 29)) + (P (t 27) - P (t 42)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 14 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hCutoff : 0 ≤ windowMass P a s :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (by linarith only [ha]))
  have hsurplus56 : P (t 57) ≤ P (t 56) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 56 ≤ 57))
  have hcost : (557107507 / 829447438) * (max 0 (s - τ)) +
      (557107507 / 829447438) * (windowLev s (t 56)) +
      (272339931 / 829447438) * (windowLev s (t 57)) +
      (175293718614 / 12364831583) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (557107507 / 829447438) * (max 0 (s - τ)) +
        (557107507 / 829447438) * (windowLev s (t 56)) +
        (272339931 / 829447438) * (windowLev s (t 57)) +
        (175293718614 / 12364831583) * a ≤
        (557107507 / 829447438) * (rectangleMix θ η 0 0 (1203 / 224000) (131 / 56000)) +
        (557107507 / 829447438) * (rectangleMix θ η (17007 / 2912000) (2221 / 420000) (17007 / 2912000) (2221 / 420000)) +
        (272339931 / 829447438) * (rectangleMix θ η (8569 / 1680000) (877 / 192000) (8569 / 1680000) (877 / 192000)) +
        (175293718614 / 12364831583) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (134226506253098957011999 / 1640956460451333496640000) (5722025043146287155468371 / 68920171338956006858880000) (245255028716309465118427 / 2871673805789833619120000) (5830312899769816654561691 / 68920171338956006858880000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (557107507 / 829447438) * hr0 +
    (272339931 / 829447438) * hr1 +
    (557107507 / 829447438) * hr2 +
    (272339931 / 829447438) * hr3 +
    (312296636 / 951140891) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 +
    (47 / 788921375216987258) * hCutoff +
    (47 / 788921375216987258) * hsurplus56 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell029 : Range (11 / 2000) (9 / 1600) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (95 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (57 / 11200) (19 / 8960) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-95 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-95 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 55) ≤ rectangleMix θ η (33 / 5824) (23 / 4480) (33 / 5824) (23 / 4480) := by
    have he : t 55 = (1 / 4) + 0 * s + (-125 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-125 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨5, 63⟩) (B := ⟨33, 5823⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨19, 255⟩) (B := ⟨23, 4479⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨5, 63⟩) (B := ⟨33, 5823⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨19, 255⟩) (B := ⟨23, 4479⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 55) ≤ windowLev s (t 55) := by
    exact profile_le_windowLev (t := t 55) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 56) ≤ rectangleMix θ η (689 / 140000) (677 / 153600) (689 / 140000) (677 / 153600) := by
    have he : t 56 = (1 / 4) + 0 * s + (-129 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-129 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨581, 7999⟩) (B := ⟨689, 139999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨439, 6399⟩) (B := ⟨677, 153599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨581, 7999⟩) (B := ⟨689, 139999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨439, 6399⟩) (B := ⟨677, 153599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 56) ≤ windowLev s (t 56) := by
    exact profile_le_windowLev (t := t 56) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 55) - P (t 56)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 55)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 55) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 12)) + (P (t 43) - P (t 55)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr6 : (P (t 0) - P (t 14)) + (P (t 41) - P (t 55)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 0 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr7 : (P (t 12) - P (t 26)) + (P (t 29) - P (t 43)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 12 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr8 : (P (t 14) - P (t 29)) + (P (t 26) - P (t 41)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 14 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (198087558 / 280609105) * (max 0 (s - τ)) +
      (198087558 / 280609105) * (windowLev s (t 55)) +
      (82521547 / 280609105) * (windowLev s (t 56)) +
      (28992301913 / 2084524780) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (198087558 / 280609105) * (max 0 (s - τ)) +
        (198087558 / 280609105) * (windowLev s (t 55)) +
        (82521547 / 280609105) * (windowLev s (t 56)) +
        (28992301913 / 2084524780) * a ≤
        (198087558 / 280609105) * (rectangleMix θ η 0 0 (57 / 11200) (19 / 8960)) +
        (198087558 / 280609105) * (rectangleMix θ η (33 / 5824) (23 / 4480) (33 / 5824) (23 / 4480)) +
        (82521547 / 280609105) * (rectangleMix θ η (689 / 140000) (677 / 153600) (689 / 140000) (677 / 153600)) +
        (28992301913 / 2084524780) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (83698100532243 / 1021417142200000) (326153191555301 / 3922241826048000) (87367672544193 / 1021417142200000) (332024506774421 / 3922241826048000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (198087558 / 280609105) * hr0 +
    (82521547 / 280609105) * hr1 +
    (198087558 / 280609105) * hr2 +
    (82521547 / 280609105) * hr3 +
    (82521547 / 280609105) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 + hcost

theorem windowBatch05 : Range (1 / 200) (9 / 1600) :=
  (Range.join
    (Range.join
      windowCell025
      windowCell026)
    (Range.join
      windowCell027
      (Range.join
        windowCell028
        windowCell029)))

end Erdos361.Row22
