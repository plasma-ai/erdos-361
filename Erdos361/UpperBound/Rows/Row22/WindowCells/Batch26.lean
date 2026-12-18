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
theorem windowCell130 : Range (129 / 4000) (131 / 4000) := by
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
  have hc1 : windowLev s (t 9) ≤ rectangleMix θ η (189 / 26000) (171 / 26000) (15403 / 1848000) (14017 / 1848000) := by
    have he : t 9 = 0 + 1 * s + (-9) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-9)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1067, 11999⟩) (B := ⟨189, 25999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1013, 11999⟩) (B := ⟨171, 25999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2673, 27999⟩) (B := ⟨15403, 1847999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2547, 27999⟩) (B := ⟨14017, 1847999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 9) ≤ windowLev s (t 9) := by
    exact profile_le_windowLev (t := t 9) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 8)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 8) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 9)) +
      (9 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 9)) +
        (9 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (189 / 26000) (171 / 26000) (15403 / 1848000) (14017 / 1848000)) +
        (9 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (3321 / 41600) (3339 / 41600) (298997 / 3696000) (300383 / 3696000) := by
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
    1 * hr5 +
    (1 / 2) * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell131 : Range (131 / 4000) (133 / 4000) := by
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
  have hc1 : windowLev s (t 9) ≤ rectangleMix θ η (171 / 26000) (6467 / 1092000) (14017 / 1848000) (3763 / 546000) := by
    have he : t 9 = 0 + 1 * s + (-9) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-9)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1013, 11999⟩) (B := ⟨171, 25999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨959, 11999⟩) (B := ⟨6467, 1091999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2547, 27999⟩) (B := ⟨14017, 1847999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2421, 27999⟩) (B := ⟨3763, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 9) ≤ windowLev s (t 9) := by
    exact profile_le_windowLev (t := t 9) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 8)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 8) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 9)) +
      (9 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 9)) +
        (9 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (171 / 26000) (6467 / 1092000) (14017 / 1848000) (3763 / 546000)) +
        (9 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (3339 / 41600) (352649 / 4368000) (300383 / 3696000) (71377 / 873600) := by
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
    1 * hr5 +
    (1 / 2) * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell132 : Range (133 / 4000) (27 / 800) := by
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
  have hc1 : windowLev s (t 9) ≤ rectangleMix θ η (6467 / 1092000) (667 / 126000) (3763 / 546000) (3167 / 509600) := by
    have he : t 9 = 0 + 1 * s + (-9) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-9)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨959, 11999⟩) (B := ⟨6467, 1091999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨181, 2399⟩) (B := ⟨667, 125999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2421, 27999⟩) (B := ⟨3763, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨459, 5599⟩) (B := ⟨3167, 509599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 9) ≤ windowLev s (t 9) := by
    exact profile_le_windowLev (t := t 9) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 8)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 8) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 9)) +
      (9 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 9)) +
        (9 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (6467 / 1092000) (667 / 126000) (3763 / 546000) (3167 / 509600)) +
        (9 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (352649 / 4368000) (81881 / 1008000) (71377 / 873600) (167459 / 2038400) := by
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
    1 * hr5 +
    (1 / 2) * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell133 : Range (27 / 800) (137 / 4000) := by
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
  have hc1 : windowLev s (t 9) ≤ rectangleMix θ η (667 / 126000) (451 / 96000) (3167 / 509600) (14197 / 2548000) := by
    have he : t 9 = 0 + 1 * s + (-9) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-9)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨181, 2399⟩) (B := ⟨667, 125999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨851, 11999⟩) (B := ⟨451, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨459, 5599⟩) (B := ⟨3167, 509599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2169, 27999⟩) (B := ⟨14197, 2547999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 9) ≤ windowLev s (t 9) := by
    exact profile_le_windowLev (t := t 9) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 8)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 8) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 2) (t 6)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 6) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 5)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 5) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 9)) +
      (9 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 9)) +
        (9 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (667 / 126000) (451 / 96000) (3167 / 509600) (14197 / 2548000)) +
        (9 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (81881 / 1008000) (7849 / 96000) (167459 / 2038400) (842209 / 10192000) := by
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
    1 * hr5 +
    (1 / 2) * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell134 : Range (137 / 4000) (139 / 4000) := by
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
  have hc1 : windowLev s (t 9) ≤ rectangleMix θ η (451 / 96000) (797 / 192000) (14197 / 2548000) (149 / 30000) := by
    have he : t 9 = 0 + 1 * s + (-9) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-9)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨851, 11999⟩) (B := ⟨451, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨797, 11999⟩) (B := ⟨797, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2169, 27999⟩) (B := ⟨14197, 2547999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2043, 27999⟩) (B := ⟨149, 29999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 9) ≤ windowLev s (t 9) := by
    exact profile_le_windowLev (t := t 9) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 4) - P (t 5)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (15 / 32) (1 / 32) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 0) - P (t 2)) + (P (t 7) - P (t 9)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (15 / 32)) (lo := (1 / 32)) (τ := τ)
      2 0 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 2) - P (t 4)) + (P (t 5) - P (t 7)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (15 / 32)) (lo := (1 / 32)) (τ := τ)
      2 2 5 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 9)) +
      (9 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 9)) +
        (9 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (451 / 96000) (797 / 192000) (14197 / 2548000) (149 / 30000)) +
        (9 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (7849 / 96000) (15809 / 192000) (842209 / 10192000) (19957 / 240000) := by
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
    1 * hr3 +
    1 * hr4 + hcost

theorem windowBatch26 : Range (129 / 4000) (139 / 4000) :=
  (Range.join
    (Range.join
      windowCell130
      windowCell131)
    (Range.join
      windowCell132
      (Range.join
        windowCell133
        windowCell134)))

end Erdos361.Row22
