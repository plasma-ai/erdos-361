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
theorem windowCell070 : Range (23 / 2000) (47 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (87 / 400) + 0 * s + (55 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (17 / 4800) (1 / 9600) (113 / 11200) (149 / 22400) := by
    have he : s - τ = (-87 / 400) + 1 * s + (-55 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-87 / 400) 1 (-55 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 25) ≤ rectangleMix θ η (223 / 31200) (419 / 62400) (223 / 31200) (419 / 62400) := by
    have he : t 25 = (87 / 400) + 0 * s + (-45 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-45 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨141, 1599⟩) (B := ⟨223, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨273, 3199⟩) (B := ⟨419, 62399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨141, 1599⟩) (B := ⟨223, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨273, 3199⟩) (B := ⟨419, 62399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 25) ≤ windowLev s (t 25) := by
    exact profile_le_windowLev (t := t 25) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 26) ≤ rectangleMix θ η (2291 / 420000) (1413 / 280000) (2291 / 420000) (1413 / 280000) := by
    have he : t 26 = (87 / 400) + 0 * s + (-49 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-49 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨613, 7999⟩) (B := ⟨2291, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1177, 15999⟩) (B := ⟨1413, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨613, 7999⟩) (B := ⟨2291, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1177, 15999⟩) (B := ⟨1413, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 26) ≤ windowLev s (t 26) := by
    exact profile_le_windowLev (t := t 26) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 25) - P (t 26)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 25)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 25) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 5)) + (P (t 20) - P (t 25)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 5) - P (t 10)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 10) - P (t 15)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 10 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (4 / 11) * (max 0 (s - τ)) +
      (4 / 11) * (windowLev s (t 25)) +
      (7 / 11) * (windowLev s (t 26)) +
      (3771 / 572) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (4 / 11) * (max 0 (s - τ)) +
        (4 / 11) * (windowLev s (t 25)) +
        (7 / 11) * (windowLev s (t 26)) +
        (3771 / 572) * a ≤
        (4 / 11) * (rectangleMix θ η (17 / 4800) (1 / 9600) (113 / 11200) (149 / 22400)) +
        (4 / 11) * (rectangleMix θ η (223 / 31200) (419 / 62400) (223 / 31200) (419 / 62400)) +
        (7 / 11) * (rectangleMix θ η (2291 / 420000) (1413 / 280000) (2291 / 420000) (1413 / 280000)) +
        (3771 / 572) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (129751 / 1560000) (2853869 / 34320000) (311419 / 3640000) (20549083 / 240240000) := by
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
    1 * hr6 +
    (1 / 2) * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell071 : Range (47 / 4000) (3 / 250) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (45 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (79 / 22400) (1 / 1400) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-45 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-45 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 26) ≤ rectangleMix θ η (4589 / 840000) (87 / 17500) (4589 / 840000) (87 / 17500) := by
    have he : t 26 = (1 / 4) + 0 * s + (-59 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-59 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1227, 15999⟩) (B := ⟨4589, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨73, 999⟩) (B := ⟨87, 17499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1227, 15999⟩) (B := ⟨4589, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨73, 999⟩) (B := ⟨87, 17499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 26) ≤ windowLev s (t 26) := by
    exact profile_le_windowLev (t := t 26) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 6)) + (P (t 20) - P (t 26)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr3 : (P (t 6) - P (t 12)) + (P (t 14) - P (t 20)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 6 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr4 : (P (t 0) - P (t 7)) + (P (t 19) - P (t 26)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 0 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 7) - P (t 14)) + (P (t 12) - P (t 19)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 7 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 26)) +
      (13 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 26)) +
        (13 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 (79 / 22400) (1 / 1400)) +
        1 * (rectangleMix θ η (4589 / 840000) (87 / 17500) (4589 / 840000) (87 / 17500)) +
        (13 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (8593 / 105000) (363 / 4375) (143413 / 1680000) (2929 / 35000) := by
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
    (1 / 2) * hr2 +
    (1 / 2) * hr3 +
    (1 / 2) * hr4 +
    (1 / 2) * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell072 : Range (3 / 250) (49 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (87 / 400) + 0 * s + (55 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (9 / 2800) 0 := by
    have he : s - τ = (-87 / 400) + 1 * s + (-55 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-87 / 400) 1 (-55 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 25) ≤ rectangleMix θ η (229 / 36400) (49 / 8320) (229 / 36400) (49 / 8320) := by
    have he : t 25 = (87 / 400) + 0 * s + (-45 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-45 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨33, 399⟩) (B := ⟨229, 36399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨51, 639⟩) (B := ⟨49, 8319⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨33, 399⟩) (B := ⟨229, 36399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨51, 639⟩) (B := ⟨49, 8319⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 25) ≤ windowLev s (t 25) := by
    exact profile_le_windowLev (t := t 25) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 5)) + (P (t 20) - P (t 25)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 5) - P (t 10)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 10) - P (t 15)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 10 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (119 / 108) * (max 0 (s - τ)) +
      1 * (windowLev s (t 25)) +
      (25 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (119 / 108) * (max 0 (s - τ)) +
        1 * (windowLev s (t 25)) +
        (25 / 4) * a ≤
        (119 / 108) * (rectangleMix θ η 0 0 (9 / 2800) 0) +
        1 * (rectangleMix θ η (229 / 36400) (49 / 8320) (229 / 36400) (49 / 8320)) +
        (25 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (2959 / 36400) (343 / 4160) (7411 / 87360) (343 / 4160) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (119 / 108) * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    (1 / 2) * hr4 +
    (11 / 108) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell073 : Range (49 / 4000) (99 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (87 / 400) + 0 * s + (55 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = (-87 / 400) + 1 * s + (-55 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-87 / 400) 1 (-55 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 25) ≤ rectangleMix θ η (49 / 8320) (3313 / 582400) (49 / 8320) (3313 / 582400) := by
    have he : t 25 = (87 / 400) + 0 * s + (-45 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (87 / 400) 0 (-45 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨51, 639⟩) (B := ⟨49, 8319⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨501, 6399⟩) (B := ⟨3313, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨51, 639⟩) (B := ⟨49, 8319⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨501, 6399⟩) (B := ⟨3313, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 25) ≤ windowLev s (t 25) := by
    exact profile_le_windowLev (t := t 25) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 5)) + (P (t 20) - P (t 25)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 5) - P (t 10)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 10) - P (t 15)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 10 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 25)) +
      (25 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 25)) +
        (25 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (49 / 8320) (3313 / 582400) (49 / 8320) (3313 / 582400)) +
        (25 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (343 / 4160) (24179 / 291200) (343 / 4160) (24179 / 291200) := by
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
    1 * hr3 +
    (1 / 2) * hr4 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell074 : Range (99 / 8000) (1 / 80) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (43 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (601 / 224000) (3 / 2240) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-43 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-43 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 25) ≤ rectangleMix θ η (2833 / 560000) (27 / 5600) (2833 / 560000) (27 / 5600) := by
    have he : t 25 = (1 / 4) + 0 * s + (-57 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-57 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2357, 31999⟩) (B := ⟨2833, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨23, 319⟩) (B := ⟨27, 5599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2357, 31999⟩) (B := ⟨2833, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨23, 319⟩) (B := ⟨27, 5599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 25) ≤ windowLev s (t 25) := by
    exact profile_le_windowLev (t := t 25) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 4)) + (P (t 21) - P (t 25)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      4 0 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hr3 : (P (t 10) - P (t 15)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 10 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 4) - P (t 10)) + (P (t 15) - P (t 21)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 4 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 25)) +
      (25 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 25)) +
        (25 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 (601 / 224000) (3 / 2240)) +
        1 * (rectangleMix θ η (2833 / 560000) (27 / 5600) (2833 / 560000) (27 / 5600)) +
        (25 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (92291 / 1120000) (929 / 11200) (1489 / 17500) (59 / 700) := by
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

theorem windowBatch14 : Range (23 / 2000) (1 / 80) :=
  (Range.join
    (Range.join
      windowCell070
      windowCell071)
    (Range.join
      windowCell072
      (Range.join
        windowCell073
        windowCell074)))

end Erdos361.Row22
