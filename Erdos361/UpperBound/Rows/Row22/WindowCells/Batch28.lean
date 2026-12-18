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
theorem windowCell140 : Range (149 / 4000) (151 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + 0 * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = 0 + 0 * s + 0 * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 0
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 8) ≤ rectangleMix θ η (3331 / 546000) (3019 / 546000) (967 / 136500) (883 / 136500) := by
    have he : t 8 = 0 + 1 * s + (-8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨487, 5999⟩) (B := ⟨3331, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨463, 5999⟩) (B := ⟨3019, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨307, 3499⟩) (B := ⟨967, 136499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨293, 3499⟩) (B := ⟨883, 136499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 8) ≤ windowLev s (t 8) := by
    exact profile_le_windowLev (t := t 8) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 8)) +
      2 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 8)) +
        2 * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (3331 / 546000) (3019 / 546000) (967 / 136500) (883 / 136500)) +
        2 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (5501 / 68250) (22121 / 273000) (8909 / 109200) (8951 / 109200) := by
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
    1 * hr4 +
    1 * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell141 : Range (151 / 4000) (153 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + 0 * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = 0 + 0 * s + 0 * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 0
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 8) ≤ rectangleMix θ η (3019 / 546000) (1573 / 315000) (883 / 136500) (1877 / 318500) := by
    have he : t 8 = 0 + 1 * s + (-8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨463, 5999⟩) (B := ⟨3019, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨439, 5999⟩) (B := ⟨1573, 314999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨293, 3499⟩) (B := ⟨883, 136499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨279, 3499⟩) (B := ⟨1877, 318499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 8) ≤ windowLev s (t 8) := by
    exact profile_le_windowLev (t := t 8) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 8)) +
      2 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 8)) +
        2 * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (3019 / 546000) (1573 / 315000) (883 / 136500) (1877 / 318500)) +
        2 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (22121 / 273000) (51341 / 630000) (8951 / 109200) (104969 / 1274000) := by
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
    1 * hr4 +
    1 * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell142 : Range (153 / 4000) (31 / 800) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + 0 * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = 0 + 0 * s + 0 * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 0
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : max 0 ((t 9) - a) ≤ rectangleMix θ η 0 0 (9 / 2800) 0 := by
    have he : (t 9) - a = 0 + 1 * s + (-10) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-10)
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : P (t 9) - P (t 10) ≤ max 0 ((t 9) - a) := by
    have h := windowPrefix_le_site (t := (t 9)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 9) - a)
    have hw : windowMass P a (t 9) ≤ max 0 ((t 9) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc2 : windowLev s (t 8) ≤ rectangleMix θ η (1573 / 315000) (43 / 9600) (1877 / 318500) (2 / 375) := by
    have he : t 8 = 0 + 1 * s + (-8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨439, 5999⟩) (B := ⟨1573, 314999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨83, 1199⟩) (B := ⟨43, 9599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨279, 3499⟩) (B := ⟨1877, 318499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨53, 699⟩) (B := ⟨2, 374⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 8) ≤ windowLev s (t 8) := by
    exact profile_le_windowLev (t := t 8) hP h420 hs₁ hs₂ ha.le hex
  have hr3 : (P (t 0) - P (t 1)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 1) - P (t 2)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 2) - P (t 3)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 3) - P (t 4)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hsurplus9 : P (t 10) ≤ P (t 9) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 9 ≤ 10))
  have hcost : 1 * (max 0 (s - τ)) +
      (60139 / 98280) * (max 0 ((t 9) - a)) +
      1 * (windowLev s (t 8)) +
      2 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (60139 / 98280) * (max 0 ((t 9) - a)) +
        1 * (windowLev s (t 8)) +
        2 * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (60139 / 98280) * (rectangleMix θ η 0 0 (9 / 2800) 0) +
        1 * (rectangleMix θ η (1573 / 315000) (43 / 9600) (1877 / 318500) (2 / 375)) +
        2 * a := by
          linarith only [hc0, hc1, hc2]
      _ = rectangleMix θ η (51341 / 630000) (787 / 9600) (5669 / 67200) (497 / 6000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (60139 / 98280) * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 +
    (60139 / 98280) * hsurplus9 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell143 : Range (31 / 800) (157 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + 0 * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = 0 + 0 * s + 0 * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 0
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 8) ≤ rectangleMix θ η (43 / 9600) (391 / 96000) (2 / 375) (3 / 625) := by
    have he : t 8 = 0 + 1 * s + (-8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨83, 1199⟩) (B := ⟨43, 9599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨391, 5999⟩) (B := ⟨391, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨53, 699⟩) (B := ⟨2, 374⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨251, 3499⟩) (B := ⟨3, 624⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 8) ≤ windowLev s (t 8) := by
    exact profile_le_windowLev (t := t 8) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 8)) +
      2 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 8)) +
        2 * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (43 / 9600) (391 / 96000) (2 / 375) (3 / 625)) +
        2 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (787 / 9600) (7927 / 96000) (497 / 6000) (833 / 10000) := by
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
    1 * hr4 +
    1 * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell144 : Range (157 / 4000) (159 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + 0 * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = 0 + 0 * s + 0 * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 0
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 8) ≤ rectangleMix θ η (391 / 96000) (367 / 96000) (3 / 625) (361 / 84000) := by
    have he : t 8 = 0 + 1 * s + (-8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨391, 5999⟩) (B := ⟨391, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨367, 5999⟩) (B := ⟨367, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨251, 3499⟩) (B := ⟨3, 624⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨237, 3499⟩) (B := ⟨361, 83999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 8) ≤ windowLev s (t 8) := by
    exact profile_le_windowLev (t := t 8) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (15 / 32)) (lo := (1 / 32)) (τ := τ)
      2 0 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 2) - P (t 4)) + (P (t 4) - P (t 6)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (15 / 32)) (lo := (1 / 32)) (τ := τ)
      2 2 4 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 8)) +
      2 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 8)) +
        2 * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (391 / 96000) (367 / 96000) (3 / 625) (361 / 84000)) +
        2 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (7927 / 96000) (7999 / 96000) (833 / 10000) (7039 / 84000) := by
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
    1 * hr3 + hcost

theorem windowBatch28 : Range (149 / 4000) (159 / 4000) :=
  (Range.join
    (Range.join
      windowCell140
      windowCell141)
    (Range.join
      windowCell142
      (Range.join
        windowCell143
        windowCell144)))

end Erdos361.Row22
