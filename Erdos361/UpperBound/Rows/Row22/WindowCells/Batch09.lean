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
theorem windowCell045 : Range (3 / 400) (61 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (69 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (71 / 11200) (937 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-69 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-69 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 40) ≤ rectangleMix θ η (851 / 145600) (9143 / 1680000) (851 / 145600) (9143 / 1680000) := by
    have he : t 40 = (1 / 4) + 0 * s + (-91 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-91 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨127, 1599⟩) (B := ⟨851, 145599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2449, 31999⟩) (B := ⟨9143, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨127, 1599⟩) (B := ⟨851, 145599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2449, 31999⟩) (B := ⟨9143, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 40) ≤ windowLev s (t 40) := by
    exact profile_le_windowLev (t := t 40) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 41) ≤ rectangleMix θ η (27 / 5600) (683 / 153600) (27 / 5600) (683 / 153600) := by
    have he : t 41 = (1 / 4) + 0 * s + (-95 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-95 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨23, 319⟩) (B := ⟨27, 5599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨441, 6399⟩) (B := ⟨683, 153599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨23, 319⟩) (B := ⟨27, 5599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨441, 6399⟩) (B := ⟨683, 153599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 41) ≤ windowLev s (t 41) := by
    exact profile_le_windowLev (t := t 41) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 40) - P (t 41)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 40)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 40) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 8)) + (P (t 32) - P (t 40)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 0 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr6 : (P (t 8) - P (t 16)) + (P (t 24) - P (t 32)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 8 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr7 : (P (t 16) - P (t 24)) + (P (t 16) - P (t 24)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 16 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hcost : (387115 / 749467) * (max 0 (s - τ)) +
      (387115 / 749467) * (windowLev s (t 40)) +
      (362352 / 749467) * (windowLev s (t 41)) +
      (99967174 / 9743071) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (387115 / 749467) * (max 0 (s - τ)) +
        (387115 / 749467) * (windowLev s (t 40)) +
        (362352 / 749467) * (windowLev s (t 41)) +
        (99967174 / 9743071) * a ≤
        (387115 / 749467) * (rectangleMix θ η 0 0 (71 / 11200) (937 / 224000)) +
        (387115 / 749467) * (rectangleMix θ η (851 / 145600) (9143 / 1680000) (851 / 145600) (9143 / 1680000)) +
        (362352 / 749467) * (rectangleMix θ η (27 / 5600) (683 / 153600) (27 / 5600) (683 / 153600)) +
        (99967174 / 9743071) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (1796209717 / 21824479040) (2723562151 / 32736718560) (933835573 / 10912239520) (111771754729 / 1309468742400) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (387115 / 749467) * hr0 +
    (362352 / 749467) * hr1 +
    (387115 / 749467) * hr2 +
    (362352 / 749467) * hr3 +
    (362352 / 749467) * hr4 +
    1 * hr5 +
    1 * hr6 +
    (1 / 2) * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell046 : Range (61 / 8000) (31 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (69 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (937 / 224000) (227 / 112000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-69 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-69 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 40) ≤ rectangleMix θ η (9143 / 1680000) (4253 / 840000) (9143 / 1680000) (4253 / 840000) := by
    have he : t 40 = (1 / 4) + 0 * s + (-91 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-91 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2449, 31999⟩) (B := ⟨9143, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1179, 15999⟩) (B := ⟨4253, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2449, 31999⟩) (B := ⟨9143, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1179, 15999⟩) (B := ⟨4253, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 40) ≤ windowLev s (t 40) := by
    exact profile_le_windowLev (t := t 40) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 41) ≤ rectangleMix θ η (683 / 153600) (211 / 51200) (683 / 153600) (211 / 51200) := by
    have he : t 41 = (1 / 4) + 0 * s + (-95 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-95 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨441, 6399⟩) (B := ⟨683, 153599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨211, 3199⟩) (B := ⟨211, 51199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨441, 6399⟩) (B := ⟨683, 153599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨211, 3199⟩) (B := ⟨211, 51199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 41) ≤ windowLev s (t 41) := by
    exact profile_le_windowLev (t := t 41) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 40) - P (t 41)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 40)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 40) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 10)) + (P (t 30) - P (t 40)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr6 : (P (t 10) - P (t 20)) + (P (t 20) - P (t 30)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hcost : (589285 / 751993) * (max 0 (s - τ)) +
      (589285 / 751993) * (windowLev s (t 40)) +
      (162708 / 751993) * (windowLev s (t 41)) +
      (7607542 / 751993) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (589285 / 751993) * (max 0 (s - τ)) +
        (589285 / 751993) * (windowLev s (t 40)) +
        (162708 / 751993) * (windowLev s (t 41)) +
        (7607542 / 751993) * a ≤
        (589285 / 751993) * (rectangleMix θ η 0 0 (937 / 224000) (227 / 112000)) +
        (589285 / 751993) * (rectangleMix θ η (9143 / 1680000) (4253 / 840000) (9143 / 1680000) (4253 / 840000)) +
        (162708 / 751993) * (rectangleMix θ η (683 / 153600) (211 / 51200) (683 / 153600) (211 / 51200)) +
        (7607542 / 751993) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (16648948061 / 202135718400) (3366052919 / 40427143680) (3462308023 / 40427143680) (1559209733 / 18375974400) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (589285 / 751993) * hr0 +
    (162708 / 751993) * hr1 +
    (589285 / 751993) * hr2 +
    (162708 / 751993) * hr3 +
    (162708 / 751993) * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell047 : Range (31 / 4000) (1 / 128) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (67 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (661 / 112000) (87 / 17920) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-67 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-67 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 39) - P (t 40) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 39)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 40) - P (t 41) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 40)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 41) - P (t 42) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 41)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr5 : P (t 42) - P (t 43) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 42)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr6 : P (t 43) - P (t 44) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 43)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 44) - P (t 45) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 44)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 45) - P (t 46) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 45)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 46) - P (t 47) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 46)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 47) - P (t 48) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 47)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 48) - P (t 49) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 48)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc12 : windowLev s (t 39) ≤ rectangleMix θ η (8133 / 1456000) (29 / 5376) (8133 / 1456000) (29 / 5376) := by
    have he : t 39 = (1 / 4) + 0 * s + (-89 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-89 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1241, 15999⟩) (B := ⟨8133, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨39, 511⟩) (B := ⟨29, 5375⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1241, 15999⟩) (B := ⟨8133, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨39, 511⟩) (B := ⟨29, 5375⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr12 : P (t 39) ≤ windowLev s (t 39) := by
    exact profile_le_windowLev (t := t 39) hP h420 hs₁ hs₂ ha.le hex
  have hc13 : windowLev s (t 40) ≤ rectangleMix θ η (1751 / 384000) (269 / 61440) (1751 / 384000) (269 / 61440) := by
    have he : t 40 = (1 / 4) + 0 * s + (-93 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-93 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1117, 15999⟩) (B := ⟨1751, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨35, 511⟩) (B := ⟨269, 61439⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1117, 15999⟩) (B := ⟨1751, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨35, 511⟩) (B := ⟨269, 61439⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr13 : P (t 40) ≤ windowLev s (t 40) := by
    exact profile_le_windowLev (t := t 40) hP h420 hs₁ hs₂ ha.le hex
  have hc14 : windowLev s (t 49) ≤ rectangleMix θ η (1 / 256000) 0 (1 / 256000) 0 := by
    have he : t 49 = (1 / 4) + 0 * s + (-129 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-129 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1, 15999⟩) (B := ⟨1, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · exact (windowLev_of_nonpos (by norm_num)).le
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1, 15999⟩) (B := ⟨1, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr14 : P (t 49) ≤ windowLev s (t 49) := by
    exact profile_le_windowLev (t := t 49) hP h420 hs₁ hs₂ ha.le hex
  have hr15 : (P (t 39) - P (t 40)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 39)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 39) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 0) - P (t 9)) + (P (t 30) - P (t 39)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 0) - P (t 10)) + (P (t 29) - P (t 39)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr18 : (P (t 9) - P (t 19)) + (P (t 20) - P (t 30)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 9 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr19 : (P (t 10) - P (t 20)) + (P (t 19) - P (t 29)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hcost : (149893328 / 313530899) * (max 0 (s - τ)) +
      (279524815 / 584680237) * (windowLev s (t 39)) +
      (464022073 / 889070015) * (windowLev s (t 40)) +
      (29 / 519821667079793555) * (windowLev s (t 49)) +
      (85012684320512663224146721959 / 8474968039158731657744909140) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (149893328 / 313530899) * (max 0 (s - τ)) +
        (279524815 / 584680237) * (windowLev s (t 39)) +
        (464022073 / 889070015) * (windowLev s (t 40)) +
        (29 / 519821667079793555) * (windowLev s (t 49)) +
        (85012684320512663224146721959 / 8474968039158731657744909140) * a ≤
        (149893328 / 313530899) * (rectangleMix θ η 0 0 (661 / 112000) (87 / 17920)) +
        (279524815 / 584680237) * (rectangleMix θ η (8133 / 1456000) (29 / 5376) (8133 / 1456000) (29 / 5376)) +
        (464022073 / 889070015) * (rectangleMix θ η (1751 / 384000) (269 / 61440) (1751 / 384000) (269 / 61440)) +
        (29 / 519821667079793555) * (rectangleMix θ η (1 / 256000) 0 (1 / 256000) 0) +
        (85012684320512663224146721959 / 8474968039158731657744909140) * a := by
          linarith only [hc0, hc12, hc13, hc14]
      _ = rectangleMix θ η (14507966516624569524448407852253 / 175236262225066697661679352064000) (75842897053448412984167864293481 / 911228563570346827840732630732800) (2143200243721786468734275298811 / 25033751746438099665954193152000) (11136842543859280167404415160463 / 130175509081478118262961804390400) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (149893328 / 313530899) * hr0 +
    (163637571 / 313530899) * hr1 +
    (51 / 183315320334143063) * hr2 +
    (29 / 519821667079793555) * hr3 +
    (29 / 519821667079793555) * hr4 +
    (29 / 519821667079793555) * hr5 +
    (29 / 519821667079793555) * hr6 +
    (29 / 519821667079793555) * hr7 +
    (29 / 519821667079793555) * hr8 +
    (29 / 519821667079793555) * hr9 +
    (29 / 519821667079793555) * hr10 +
    (29 / 519821667079793555) * hr11 +
    (279524815 / 584680237) * hr12 +
    (464022073 / 889070015) * hr13 +
    (29 / 519821667079793555) * hr14 +
    (163637571 / 313530899) * hr15 +
    (1 / 2) * hr16 +
    (1 / 2) * hr17 +
    (1 / 2) * hr18 +
    (1 / 2) * hr19 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell048 : Range (1 / 128) (63 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (67 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (87 / 17920) (853 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-67 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-67 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : windowMass P a s ≤ (1 / 2) * a := by
    have h := window_le_half (t := s) hP hy (by linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr4 : P (t 7) - P (t 8) ≤ P (t 6) - P (t 7) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 6
  have hr5 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr6 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr7 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr8 : P (t 13) - P (t 14) ≤ P (t 12) - P (t 13) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 12
  have hr9 : P (t 16) - P (t 17) ≤ P (t 15) - P (t 16) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 15
  have hr10 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr11 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr12 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr13 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr14 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr15 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr16 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr17 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr18 : P (t 26) - P (t 27) ≤ P (t 25) - P (t 26) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 25
  have hr19 : P (t 27) - P (t 28) ≤ P (t 26) - P (t 27) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 26
  have hr20 : P (t 28) - P (t 29) ≤ P (t 27) - P (t 28) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hr21 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr22 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr23 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr24 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr25 : P (t 38) - P (t 39) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 38)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr26 : P (t 39) - P (t 40) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 39)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr27 : P (t 40) - P (t 41) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 40)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr28 : P (t 41) - P (t 42) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 41)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr29 : P (t 42) - P (t 43) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 42)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr30 : P (t 43) - P (t 44) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 43)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr31 : P (t 44) - P (t 45) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 44)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr32 : P (t 45) - P (t 46) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 45)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr33 : P (t 46) - P (t 47) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 46)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr34 : P (t 47) - P (t 48) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 47)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr35 : P (t 48) - P (t 49) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 48)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc36 : windowLev s (t 38) ≤ rectangleMix θ η (5 / 768) (3677 / 582400) (5 / 768) (3677 / 582400) := by
    have he : t 38 = (1 / 4) + 0 * s + (-85 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-85 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨43, 511⟩) (B := ⟨5, 767⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨529, 6399⟩) (B := ⟨3677, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨43, 511⟩) (B := ⟨5, 767⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨529, 6399⟩) (B := ⟨3677, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr36 : P (t 38) ≤ windowLev s (t 38) := by
    exact profile_le_windowLev (t := t 38) hP h420 hs₁ hs₂ ha.le hex
  have hc37 : windowLev s (t 39) ≤ rectangleMix θ η (29 / 5376) (2917 / 560000) (29 / 5376) (2917 / 560000) := by
    have he : t 39 = (1 / 4) + 0 * s + (-89 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-89 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨39, 511⟩) (B := ⟨29, 5375⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2393, 31999⟩) (B := ⟨2917, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨39, 511⟩) (B := ⟨29, 5375⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2393, 31999⟩) (B := ⟨2917, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr37 : P (t 39) ≤ windowLev s (t 39) := by
    exact profile_le_windowLev (t := t 39) hP h420 hs₁ hs₂ ha.le hex
  have hc38 : windowLev s (t 40) ≤ rectangleMix θ η (269 / 61440) (3223 / 768000) (269 / 61440) (3223 / 768000) := by
    have he : t 40 = (1 / 4) + 0 * s + (-93 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-93 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨35, 511⟩) (B := ⟨269, 61439⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2141, 31999⟩) (B := ⟨3223, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨35, 511⟩) (B := ⟨269, 61439⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2141, 31999⟩) (B := ⟨3223, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr38 : P (t 40) ≤ windowLev s (t 40) := by
    exact profile_le_windowLev (t := t 40) hP h420 hs₁ hs₂ ha.le hex
  have hc39 : windowLev s (t 49) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 49 = (1 / 4) + 0 * s + (-129 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-129 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr39 : P (t 49) ≤ windowLev s (t 49) := by
    exact profile_le_windowLev (t := t 49) hP h420 hs₁ hs₂ ha.le hex
  have hr40 : (P (t 34) - P (t 35)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 34)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 34) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr41 : (P (t 38) - P (t 39)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 38)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 38) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr42 : (P (t 0) - P (t 5)) + (P (t 35) - P (t 40)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr43 : (P (t 0) - P (t 9)) + (P (t 29) - P (t 38)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr44 : (P (t 4) - P (t 13)) + (P (t 25) - P (t 34)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 4 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr45 : (P (t 5) - P (t 14)) + (P (t 24) - P (t 33)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 5 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr46 : (P (t 6) - P (t 15)) + (P (t 23) - P (t 32)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 6 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr47 : (P (t 9) - P (t 18)) + (P (t 20) - P (t 29)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr48 : (P (t 11) - P (t 20)) + (P (t 18) - P (t 27)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 11 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr49 : (P (t 12) - P (t 21)) + (P (t 17) - P (t 26)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 12 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr50 : (P (t 14) - P (t 23)) + (P (t 15) - P (t 24)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 14 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (395884645 / 685707033) * (max 0 (s - τ)) +
      (241345699 / 418031983) * (windowLev s (t 38)) +
      (46710568 / 418737299) * (windowLev s (t 39)) +
      (14 / 45) * (windowLev s (t 40)) +
      (902 / 7877051255566526265) * (windowLev s (t 49)) +
      (8331301483005199949997290425319447231 / 849667648376110445008280731262503665) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (395884645 / 685707033) * (max 0 (s - τ)) +
        (241345699 / 418031983) * (windowLev s (t 38)) +
        (46710568 / 418737299) * (windowLev s (t 39)) +
        (14 / 45) * (windowLev s (t 40)) +
        (902 / 7877051255566526265) * (windowLev s (t 49)) +
        (8331301483005199949997290425319447231 / 849667648376110445008280731262503665) * a ≤
        (395884645 / 685707033) * (rectangleMix θ η 0 0 (87 / 17920) (853 / 224000)) +
        (241345699 / 418031983) * (rectangleMix θ η (5 / 768) (3677 / 582400) (5 / 768) (3677 / 582400)) +
        (46710568 / 418737299) * (rectangleMix θ η (29 / 5376) (2917 / 560000) (29 / 5376) (2917 / 560000)) +
        (14 / 45) * (rectangleMix θ η (269 / 61440) (3223 / 768000) (269 / 61440) (3223 / 768000)) +
        (902 / 7877051255566526265) * (rectangleMix θ η 0 0 0 0) +
        (8331301483005199949997290425319447231 / 849667648376110445008280731262503665) * a := by
          linarith only [hc0, hc36, hc37, hc38, hc39]
      _ = rectangleMix θ η (2148881903082055361396546815434390155311 / 26101790158114112870654384064384112588800) (70196623708699689096609683670165953704609 / 848308180138708668296267482092483659136000) (2222043233537918511679734181481735192011 / 26101790158114112870654384064384112588800) (10294521282991603031367972774588242684227 / 121186882876958381185181068870354808448000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (395884645 / 685707033) * hr0 +
    (289822388 / 685707033) * hr1 +
    (631 / 4853979355524082245) * hr2 +
    (2 / 45) * hr3 +
    (14 / 135) * hr4 +
    (28 / 135) * hr5 +
    (14 / 45) * hr6 +
    (7 / 45) * hr7 +
    (1 / 45) * hr8 +
    (13 / 135) * hr9 +
    (26 / 135) * hr10 +
    (14 / 45) * hr11 +
    (7 / 45) * hr12 +
    (16 / 135) * hr13 +
    (29 / 135) * hr14 +
    (14 / 45) * hr15 +
    (14 / 45) * hr16 +
    (13 / 45) * hr17 +
    (14 / 45) * hr18 +
    (14 / 45) * hr19 +
    (7 / 45) * hr20 +
    (14 / 135) * hr21 +
    (28 / 135) * hr22 +
    (14 / 45) * hr23 +
    (4 / 15) * hr24 +
    (163 / 8877487838588906985) * hr25 +
    (902 / 7877051255566526265) * hr26 +
    (902 / 7877051255566526265) * hr27 +
    (902 / 7877051255566526265) * hr28 +
    (902 / 7877051255566526265) * hr29 +
    (902 / 7877051255566526265) * hr30 +
    (902 / 7877051255566526265) * hr31 +
    (902 / 7877051255566526265) * hr32 +
    (902 / 7877051255566526265) * hr33 +
    (902 / 7877051255566526265) * hr34 +
    (902 / 7877051255566526265) * hr35 +
    (241345699 / 418031983) * hr36 +
    (46710568 / 418737299) * hr37 +
    (14 / 45) * hr38 +
    (902 / 7877051255566526265) * hr39 +
    (14 / 45) * hr40 +
    (52643113 / 471919651) * hr41 +
    (14 / 45) * hr42 +
    (31 / 45) * hr43 +
    (2 / 45) * hr44 +
    (2 / 9) * hr45 +
    (4 / 27) * hr46 +
    (58 / 135) * hr47 +
    (7 / 45) * hr48 +
    (1 / 45) * hr49 +
    (11 / 45) * hr50 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell049 : Range (63 / 8000) (1 / 125) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (65 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (23 / 19200) 0 (347 / 44800) (1 / 175) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-65 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-65 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr3 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr4 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hc5 : windowLev s (t 37) ≤ rectangleMix θ η (4313 / 624000) (127 / 19500) (4313 / 624000) (127 / 19500) := by
    have he : t 37 = (1 / 4) + 0 * s + (-83 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-83 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2771, 31999⟩) (B := ⟨4313, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨21, 249⟩) (B := ⟨127, 19499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2771, 31999⟩) (B := ⟨4313, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨21, 249⟩) (B := ⟨127, 19499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr5 : P (t 37) ≤ windowLev s (t 37) := by
    exact profile_le_windowLev (t := t 37) hP h420 hs₁ hs₂ ha.le hex
  have hc6 : windowLev s (t 38) ≤ rectangleMix θ η (16747 / 2912000) (47 / 8750) (16747 / 2912000) (47 / 8750) := by
    have he : t 38 = (1 / 4) + 0 * s + (-87 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-87 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2519, 31999⟩) (B := ⟨16747, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨19, 249⟩) (B := ⟨47, 8749⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2519, 31999⟩) (B := ⟨16747, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨19, 249⟩) (B := ⟨47, 8749⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 38) ≤ windowLev s (t 38) := by
    exact profile_le_windowLev (t := t 38) hP h420 hs₁ hs₂ ha.le hex
  have hr7 : (P (t 0) - P (t 1)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 0)) (v := (t 33))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inr (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 0) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 37) - P (t 38)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 37)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 37) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 0) - P (t 9)) + (P (t 28) - P (t 37)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr10 : (P (t 1) - P (t 10)) + (P (t 27) - P (t 36)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 1 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 9) - P (t 18)) + (P (t 19) - P (t 28)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 10) - P (t 19)) + (P (t 18) - P (t 27)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 10 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (411985311 / 999836437) * (max 0 (s - τ)) +
      (411985311 / 999836437) * (windowLev s (t 37)) +
      (587851126 / 999836437) * (windowLev s (t 38)) +
      (249190497081 / 25995747362) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (411985311 / 999836437) * (max 0 (s - τ)) +
        (411985311 / 999836437) * (windowLev s (t 37)) +
        (587851126 / 999836437) * (windowLev s (t 38)) +
        (249190497081 / 25995747362) * a ≤
        (411985311 / 999836437) * (rectangleMix θ η (23 / 19200) 0 (347 / 44800) (1 / 175)) +
        (411985311 / 999836437) * (rectangleMix θ η (4313 / 624000) (127 / 19500) (4313 / 624000) (127 / 19500)) +
        (587851126 / 999836437) * (rectangleMix θ η (16747 / 2912000) (47 / 8750) (16747 / 2912000) (47 / 8750)) +
        (249190497081 / 25995747362) * a := by
          linarith only [hc0, hc5, hc6]
      _ = rectangleMix θ η (239360069008703 / 2911523704544000) (18772113774107 / 227462789417500) (247215255605103 / 2911523704544000) (19307694678407 / 227462789417500) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (411985311 / 999836437) * hr0 +
    (587851126 / 999836437) * hr1 +
    (1 / 2) * hr2 +
    (1 / 2) * hr3 +
    (1 / 2) * hr4 +
    (411985311 / 999836437) * hr5 +
    (587851126 / 999836437) * hr6 +
    (1 / 2) * hr7 +
    (587851126 / 999836437) * hr8 +
    (1 / 2) * hr9 +
    (1 / 2) * hr10 +
    (1 / 2) * hr11 +
    (1 / 2) * hr12 + hcost

theorem windowBatch09 : Range (3 / 400) (1 / 125) :=
  (Range.join
    (Range.join
      windowCell045
      windowCell046)
    (Range.join
      windowCell047
      (Range.join
        windowCell048
        windowCell049)))

end Erdos361.Row22
