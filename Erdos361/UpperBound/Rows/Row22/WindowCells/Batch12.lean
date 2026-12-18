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
theorem windowCell060 : Range (77 / 8000) (39 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (55 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (151 / 44800) (37 / 22400) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-55 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-55 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 32) ≤ rectangleMix θ η (8653 / 1680000) (1357 / 280000) (8653 / 1680000) (1357 / 280000) := by
    have he : t 32 = (1 / 4) + 0 * s + (-73 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-73 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2379, 31999⟩) (B := ⟨8653, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1153, 15999⟩) (B := ⟨1357, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2379, 31999⟩) (B := ⟨8653, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1153, 15999⟩) (B := ⟨1357, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 32) ≤ windowLev s (t 32) := by
    exact profile_le_windowLev (t := t 32) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 6)) + (P (t 26) - P (t 32)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      6 0 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr3 : (P (t 6) - P (t 14)) + (P (t 18) - P (t 26)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 6 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr4 : (P (t 0) - P (t 9)) + (P (t 23) - P (t 32)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 9) - P (t 18)) + (P (t 14) - P (t 23)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 32)) +
      8 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 32)) +
        8 * a ≤
        1 * (rectangleMix θ η 0 0 (151 / 44800) (37 / 22400)) +
        1 * (rectangleMix θ η (8653 / 1680000) (1357 / 280000) (8653 / 1680000) (1357 / 280000)) +
        8 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (138013 / 1680000) (23197 / 280000) (287351 / 3360000) (47319 / 560000) := by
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
theorem windowCell061 : Range (39 / 4000) (79 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (43 / 200) + 0 * s + (67 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (41 / 48000) 0 (829 / 112000) (1189 / 224000) := by
    have he : s - τ = (-43 / 200) + 1 * s + (-67 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-43 / 200) 1 (-67 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 0) - P (t 1) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 0)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 1) - P (t 2) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 1)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 2) - P (t 3) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 2)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr5 : P (t 3) - P (t 4) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 3)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr6 : P (t 4) - P (t 5) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 4)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr8 : P (t 5) - P (t 6) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 5)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr10 : P (t 7) - P (t 8) ≤ P (t 6) - P (t 7) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 6
  have hr11 : P (t 7) - P (t 8) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 7)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 8) - P (t 9) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 8)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr13 : P (t 9) - P (t 10) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 9)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr15 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr16 : P (t 11) - P (t 12) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 11)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 12) - P (t 13) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 12)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr19 : P (t 14) - P (t 15) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 14)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr21 : P (t 15) - P (t 16) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 15)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 16) - P (t 17) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 16)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr23 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr24 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr25 : P (t 18) - P (t 19) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 18)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr26 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr27 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr28 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr29 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr30 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr31 : P (t 22) - P (t 23) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 22)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr32 : P (t 23) - P (t 24) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 23)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr33 : P (t 24) - P (t 25) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 24)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr34 : P (t 25) - P (t 26) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 25)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr35 : P (t 26) - P (t 27) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 26)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr36 : P (t 27) - P (t 28) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 27)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr37 : P (t 28) - P (t 29) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 28)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr38 : P (t 29) - P (t 30) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 29)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr39 : P (t 30) - P (t 31) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 30)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr40 : P (t 31) - P (t 32) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 31)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr41 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr42 : P (t 33) - P (t 34) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 33)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr43 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr44 : P (t 35) - P (t 36) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 35)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr45 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr46 : P (t 37) - P (t 38) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 37)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr47 : P (t 38) - P (t 39) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 38)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc48 : windowLev s (t 30) ≤ rectangleMix θ η (163 / 24000) (4079 / 624000) (163 / 24000) (4079 / 624000) := by
    have he : t 30 = (43 / 200) + 0 * s + (-53 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-53 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1373, 15999⟩) (B := ⟨163, 23999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2693, 31999⟩) (B := ⟨4079, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1373, 15999⟩) (B := ⟨163, 23999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2693, 31999⟩) (B := ⟨4079, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr48 : P (t 30) ≤ windowLev s (t 30) := by
    exact profile_le_windowLev (t := t 30) hP h420 hs₁ hs₂ ha.le hex
  have hc49 : windowLev s (t 31) ≤ rectangleMix θ η (4519 / 840000) (8639 / 1680000) (4519 / 840000) (8639 / 1680000) := by
    have he : t 31 = (43 / 200) + 0 * s + (-57 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-57 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1217, 15999⟩) (B := ⟨4519, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2377, 31999⟩) (B := ⟨8639, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1217, 15999⟩) (B := ⟨4519, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2377, 31999⟩) (B := ⟨8639, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr49 : P (t 31) ≤ windowLev s (t 31) := by
    exact profile_le_windowLev (t := t 31) hP h420 hs₁ hs₂ ha.le hex
  have hc50 : windowLev s (t 32) ≤ rectangleMix θ η (1061 / 256000) (2061 / 512000) (1061 / 256000) (2061 / 512000) := by
    have he : t 32 = (43 / 200) + 0 * s + (-61 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-61 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1061, 15999⟩) (B := ⟨1061, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2061, 31999⟩) (B := ⟨2061, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1061, 15999⟩) (B := ⟨1061, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2061, 31999⟩) (B := ⟨2061, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr50 : P (t 32) ≤ windowLev s (t 32) := by
    exact profile_le_windowLev (t := t 32) hP h420 hs₁ hs₂ ha.le hex
  have hc51 : windowLev s (t 39) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 39 = (43 / 200) + 0 * s + (-89 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-89 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr51 : P (t 39) ≤ windowLev s (t 39) := by
    exact profile_le_windowLev (t := t 39) hP h420 hs₁ hs₂ ha.le hex
  have hr52 : (P (t 27) - P (t 28)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr53 : (P (t 28) - P (t 29)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 28)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 28) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr54 : (P (t 0) - P (t 3)) + (P (t 29) - P (t 32)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      3 0 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr55 : (P (t 0) - P (t 5)) + (P (t 26) - P (t 31)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr56 : (P (t 0) - P (t 7)) + (P (t 23) - P (t 30)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 0 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr57 : (P (t 3) - P (t 10)) + (P (t 20) - P (t 27)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 3 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr58 : (P (t 4) - P (t 11)) + (P (t 19) - P (t 26)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 4 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr59 : (P (t 7) - P (t 14)) + (P (t 16) - P (t 23)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 7 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr60 : (P (t 8) - P (t 15)) + (P (t 15) - P (t 22)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 8 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr61 : (P (t 9) - P (t 16)) + (P (t 14) - P (t 21)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr62 : (P (t 10) - P (t 17)) + (P (t 13) - P (t 20)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 10 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr63 : (P (t 11) - P (t 18)) + (P (t 12) - P (t 19)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 11 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus6 : P (t 7) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 7))
  have hsurplus10 : P (t 11) ≤ P (t 10) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 10 ≤ 11))
  have hsurplus13 : P (t 14) ≤ P (t 13) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 13 ≤ 14))
  have hsurplus17 : P (t 18) ≤ P (t 17) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 17 ≤ 18))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus21 : P (t 22) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 22))
  have hcost : (17875033 / 42005697) * (max 0 (s - τ)) +
      (353654651 / 656817524) * (windowLev s (t 30)) +
      (46978399 / 269475906) * (windowLev s (t 31)) +
      (12065332 / 42005697) * (windowLev s (t 32)) +
      (636267 / 413047846556759092539476) * (windowLev s (t 39)) +
      (553205050043961708170423769172641506286836445495069080842750253959245397216729621880222504598492438463251860023 / 70445878718906341373483824187407002797701166392883550927283232154239234128832795914022018698625714633706090840) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (17875033 / 42005697) * (max 0 (s - τ)) +
        (353654651 / 656817524) * (windowLev s (t 30)) +
        (46978399 / 269475906) * (windowLev s (t 31)) +
        (12065332 / 42005697) * (windowLev s (t 32)) +
        (636267 / 413047846556759092539476) * (windowLev s (t 39)) +
        (553205050043961708170423769172641506286836445495069080842750253959245397216729621880222504598492438463251860023 / 70445878718906341373483824187407002797701166392883550927283232154239234128832795914022018698625714633706090840) * a ≤
        (17875033 / 42005697) * (rectangleMix θ η (41 / 48000) 0 (829 / 112000) (1189 / 224000)) +
        (353654651 / 656817524) * (rectangleMix θ η (163 / 24000) (4079 / 624000) (163 / 24000) (4079 / 624000)) +
        (46978399 / 269475906) * (rectangleMix θ η (4519 / 840000) (8639 / 1680000) (4519 / 840000) (8639 / 1680000)) +
        (12065332 / 42005697) * (rectangleMix θ η (1061 / 256000) (2061 / 512000) (1061 / 256000) (2061 / 512000)) +
        (636267 / 413047846556759092539476) * (rectangleMix θ η 0 0 0 0) +
        (553205050043961708170423769172641506286836445495069080842750253959245397216729621880222504598492438463251860023 / 70445878718906341373483824187407002797701166392883550927283232154239234128832795914022018698625714633706090840) * a := by
          linarith only [hc0, hc48, hc49, hc50, hc51]
      _ = rectangleMix θ η (3585783091458751388787993466249988281837623632889668772695082522904437906985493879273294710050130288886179321459 / 43351309980865440845220814884558155567816102395620646724481989017993374848512489793244319199154285928434517440000) (2839006043577857491380505064224623969521986493243663049031199150322149379056998331845162418659432629570355079339 / 34155577560681862484113369302985213477673292796549600449591870135388719577615901049222796944788225276948407680000) (3706571229257473671970010555019207723229737096445634244197447911206423990948839521181253664293169954429927853459 / 43351309980865440845220814884558155567816102395620646724481989017993374848512489793244319199154285928434517440000) (2916155723162768662088952921295112601984709543086000168577152117552884870785156744529927772202187344872409668559 / 34155577560681862484113369302985213477673292796549600449591870135388719577615901049222796944788225276948407680000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (17875033 / 42005697) * hr0 +
    (24130664 / 42005697) * hr1 +
    (8623568 / 5119529604338264353431195) * hr2 +
    (8623568 / 5119529604338264353431195) * hr3 +
    (8623568 / 5119529604338264353431195) * hr4 +
    (8623568 / 5119529604338264353431195) * hr5 +
    (17344272890732969 / 153287764269208368567597275698630) * hr6 +
    (46978399 / 269475906) * hr7 +
    (8623568 / 5119529604338264353431195) * hr8 +
    (46978399 / 269475906) * hr9 +
    (63843454 / 366216665) * hr10 +
    (4163597 / 3748989990812810255948940) * hr11 +
    (4259185186060943 / 147986370486909960776520407526372) * hr12 +
    (4259185186060943 / 147986370486909960776520407526372) * hr13 +
    (5679625 / 55353989) * hr14 +
    (50040982 / 542081449) * hr15 +
    (205303784338672944010308305169869 / 10235490012875765901971456945557018808309041154636) * hr16 +
    (852388508440094678501887 / 132172813185736524464241901439610289372148) * hr17 +
    (157153447 / 901458296) * hr18 +
    (3400633118329973392215845338286599 / 69717034513302669482110394858850040816053089912840) * hr19 +
    (12429893 / 142599865) * hr20 +
    (3170740111561241035174968 / 77338058590901990525483382826231199070415) * hr21 +
    (13298452240202116974914140671361721 / 383161300237227499771622298928071022749581508454540) * hr22 +
    (101075936 / 579788371) * hr23 +
    (8870324 / 50881653) * hr24 +
    (288628844023405997871470069618013082955093 / 3975235652545651721420100267549786372380493379305988749996) * hr25 +
    (48481746 / 591098059) * hr26 +
    (53838123508367882021960746427651 / 145840360922688120479158079349121062735860206440) * hr27 +
    (60474607 / 843122616) * hr28 +
    (46978399 / 269475906) * hr29 +
    (63843454 / 366216665) * hr30 +
    (4163597 / 3748989990812810255948940) * hr31 +
    (8623568 / 5119529604338264353431195) * hr32 +
    (8623568 / 5119529604338264353431195) * hr33 +
    (8623568 / 5119529604338264353431195) * hr34 +
    (8623568 / 5119529604338264353431195) * hr35 +
    (8623568 / 5119529604338264353431195) * hr36 +
    (8623568 / 5119529604338264353431195) * hr37 +
    (8623568 / 5119529604338264353431195) * hr38 +
    (1141790633 / 10103946314688575035009620) * hr39 +
    (636267 / 413047846556759092539476) * hr40 +
    (636267 / 413047846556759092539476) * hr41 +
    (636267 / 413047846556759092539476) * hr42 +
    (636267 / 413047846556759092539476) * hr43 +
    (636267 / 413047846556759092539476) * hr44 +
    (636267 / 413047846556759092539476) * hr45 +
    (636267 / 413047846556759092539476) * hr46 +
    (636267 / 413047846556759092539476) * hr47 +
    (353654651 / 656817524) * hr48 +
    (46978399 / 269475906) * hr49 +
    (12065332 / 42005697) * hr50 +
    (636267 / 413047846556759092539476) * hr51 +
    (12065332 / 42005697) * hr52 +
    (12065332 / 42005697) * hr53 +
    (12065332 / 42005697) * hr54 +
    (63843454 / 366216665) * hr55 +
    (537575735 / 998401017) * hr56 +
    (12065332 / 42005697) * hr57 +
    (63843454 / 366216665) * hr58 +
    (88734743 / 243706988) * hr59 +
    (172038528 / 986841595) * hr60 +
    (5679625 / 55353989) * hr61 +
    (63843454 / 366216665) * hr62 +
    (62566371 / 677765857) * hr63 +
    (137851699 / 1255713725664628357922466) * hsurplus6 +
    (17610324768720674642433679 / 75509041265232735838236957291557833727740) * hsurplus10 +
    (57236932035021581704225879549618991 / 148935348689925473560622271754438797951854307424760) * hsurplus13 +
    (503545288232396794798371918174102749733311 / 3899176064339885465087453012224076347779862441680094110924) * hsurplus17 +
    (601939742582036741215300243377241057 / 1477694065201898416048636042085158692297702110689208) * hsurplus20 +
    (1786444969922073 / 21605932737852276396918091077020) * hsurplus21 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell062 : Range (79 / 8000) (1 / 100) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (43 / 200) + 0 * s + (67 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1189 / 224000) (9 / 2800) := by
    have he : s - τ = (-43 / 200) + 1 * s + (-67 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-43 / 200) 1 (-67 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 3) - P (t 4) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 3)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 4) - P (t 5) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 4)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr5 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr6 : P (t 6) - P (t 7) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 6)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 7) - P (t 8) ≤ P (t 6) - P (t 7) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 6
  have hr8 : P (t 7) - P (t 8) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 7)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr10 : P (t 8) - P (t 9) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 8)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 9) - P (t 10) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 9)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr13 : P (t 10) - P (t 11) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 10)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr15 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr16 : P (t 13) - P (t 14) ≤ P (t 12) - P (t 13) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 12
  have hr17 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr18 : P (t 14) - P (t 15) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 14)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr19 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr20 : P (t 18) - P (t 19) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 18)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr21 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr23 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr24 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr25 : P (t 22) - P (t 23) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 22)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr26 : P (t 23) - P (t 24) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 23)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr27 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr28 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr29 : P (t 25) - P (t 26) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 25)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr30 : P (t 26) - P (t 27) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 26)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc31 : windowLev s (t 30) ≤ rectangleMix θ η (4079 / 624000) (229 / 36400) (4079 / 624000) (229 / 36400) := by
    have he : t 30 = (43 / 200) + 0 * s + (-53 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-53 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2693, 31999⟩) (B := ⟨4079, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨33, 399⟩) (B := ⟨229, 36399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2693, 31999⟩) (B := ⟨4079, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨33, 399⟩) (B := ⟨229, 36399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr31 : P (t 30) ≤ windowLev s (t 30) := by
    exact profile_le_windowLev (t := t 30) hP h420 hs₁ hs₂ ha.le hex
  have hc32 : windowLev s (t 31) ≤ rectangleMix θ η (8639 / 1680000) (103 / 21000) (8639 / 1680000) (103 / 21000) := by
    have he : t 31 = (43 / 200) + 0 * s + (-57 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-57 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2377, 31999⟩) (B := ⟨8639, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨29, 399⟩) (B := ⟨103, 20999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2377, 31999⟩) (B := ⟨8639, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨29, 399⟩) (B := ⟨103, 20999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr32 : P (t 31) ≤ windowLev s (t 31) := by
    exact profile_le_windowLev (t := t 31) hP h420 hs₁ hs₂ ha.le hex
  have hc33 : windowLev s (t 32) ≤ rectangleMix θ η (2061 / 512000) (1 / 256) (2061 / 512000) (1 / 256) := by
    have he : t 32 = (43 / 200) + 0 * s + (-61 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-61 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2061, 31999⟩) (B := ⟨2061, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1, 15⟩) (B := ⟨1, 255⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2061, 31999⟩) (B := ⟨2061, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1, 15⟩) (B := ⟨1, 255⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr33 : P (t 32) ≤ windowLev s (t 32) := by
    exact profile_le_windowLev (t := t 32) hP h420 hs₁ hs₂ ha.le hex
  have hr34 : (P (t 27) - P (t 28)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr35 : (P (t 28) - P (t 29)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 28)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 28) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 0) - P (t 3)) + (P (t 29) - P (t 32)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      3 0 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr37 : (P (t 0) - P (t 5)) + (P (t 26) - P (t 31)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr38 : (P (t 0) - P (t 7)) + (P (t 23) - P (t 30)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 0 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr39 : (P (t 3) - P (t 10)) + (P (t 20) - P (t 27)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 3 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr40 : (P (t 4) - P (t 11)) + (P (t 19) - P (t 26)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 4 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr41 : (P (t 5) - P (t 12)) + (P (t 18) - P (t 25)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 5 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr42 : (P (t 7) - P (t 14)) + (P (t 16) - P (t 23)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 7 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr43 : (P (t 9) - P (t 16)) + (P (t 14) - P (t 21)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr44 : (P (t 11) - P (t 18)) + (P (t 12) - P (t 19)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 11 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 39)
  have hCutoff : 0 ≤ windowMass P a s :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (by linarith only [ha]))
  have hsurplus0 : P (t 3) ≤ P (t 0) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 0 ≤ 3))
  have hsurplus5 : P (t 6) ≤ P (t 5) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 5 ≤ 6))
  have hsurplus11 : P (t 12) ≤ P (t 11) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 11 ≤ 12))
  have hsurplus12 : P (t 13) ≤ P (t 12) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 12 ≤ 13))
  have hsurplus13 : P (t 14) ≤ P (t 13) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 13 ≤ 14))
  have hsurplus15 : P (t 16) ≤ P (t 15) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 15 ≤ 16))
  have hsurplus16 : P (t 18) ≤ P (t 16) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 16 ≤ 18))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus21 : P (t 22) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 22))
  have hsurplus24 : P (t 25) ≤ P (t 24) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 24 ≤ 25))
  have hsurplus27 : P (t 32) ≤ P (t 27) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 27 ≤ 32))
  have hsurplus32 : P (t 39) ≤ P (t 32) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 32 ≤ 39))
  have hcost : (440694448 / 746209863) * (max 0 (s - τ)) +
      (481225409 / 832043875) * (windowLev s (t 30)) +
      (210114449 / 968612518) * (windowLev s (t 31)) +
      (128786995 / 629114743) * (windowLev s (t 32)) +
      (58836526640412817781733046355609691834934018724918510929218241031104364734918668745930111769624734566925660665130973236734448787 / 7567701369187751813243953668105382473118763914624246483850592156923467118933192227050426228602415222026854092186043912059042000) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (440694448 / 746209863) * (max 0 (s - τ)) +
        (481225409 / 832043875) * (windowLev s (t 30)) +
        (210114449 / 968612518) * (windowLev s (t 31)) +
        (128786995 / 629114743) * (windowLev s (t 32)) +
        (58836526640412817781733046355609691834934018724918510929218241031104364734918668745930111769624734566925660665130973236734448787 / 7567701369187751813243953668105382473118763914624246483850592156923467118933192227050426228602415222026854092186043912059042000) * a ≤
        (440694448 / 746209863) * (rectangleMix θ η 0 0 (1189 / 224000) (9 / 2800)) +
        (481225409 / 832043875) * (rectangleMix θ η (4079 / 624000) (229 / 36400) (4079 / 624000) (229 / 36400)) +
        (210114449 / 968612518) * (rectangleMix θ η (8639 / 1680000) (103 / 21000) (8639 / 1680000) (103 / 21000)) +
        (128786995 / 629114743) * (rectangleMix θ η (2061 / 512000) (1 / 256) (2061 / 512000) (1 / 256)) +
        (58836526640412817781733046355609691834934018724918510929218241031104364734918668745930111769624734566925660665130973236734448787 / 7567701369187751813243953668105382473118763914624246483850592156923467118933192227050426228602415222026854092186043912059042000) * a := by
          linarith only [hc0, hc31, hc32, hc33]
      _ = rectangleMix θ η (228741127342250918306097913676579418163053507723892232606124123054275924777984904628393203587148637515636188650825475172402058585094070047737 / 2772778737151579869869085476143848155045415787168077541832480147860900893023303137601464419719281669402936415159520259052020682161374374400000) (14426961990428449250158372482261974823327255631204732305037092877868523284887550528022670095721734114323269059109535146328011281814990026977 / 173298671071973741866817842258990509690338486698004846364530009241306305813956446100091526232455104337683525947470016190751292635085898400000) (19686114439618649542710856760778085588083456933055842490219686378141157244387167932078044325719221514164820078057574400942813883680927701174111350359 / 229897204619910380547618677898732300007693608146747588940465753342833622048832965568562101470899963664841830461544081739214762567645079534748300800000) (1223446888284105973076158540072007576103791551325124062994087358511643714680773963498846919348650705389617494526340005076742719729431805043928352239 / 14368575288744398784226167368670768750480850509171724308779109583927101378052060348035131341931247729052614403846505108700922660477817470921768800000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (440694448 / 746209863) * hr0 +
    (305515415 / 746209863) * hr1 +
    (59645564 / 2427044855531387286216125) * hr2 +
    (59645564 / 2427044855531387286216125) * hr3 +
    (69828995 / 526628913) * hr4 +
    (72094312 / 412534055) * hr5 +
    (4609512714795080684421972264874949 / 16792619712180575929848848013209854623541622770500) * hr6 +
    (47348631 / 218273788) * hr7 +
    (286842675612749741365005907 / 3396704903848021446557091093640794336949128) * hr8 +
    (47348631 / 436547576) * hr9 +
    (286842675612749741365005907 / 3396704903848021446557091093640794336949128) * hr10 +
    (4023578324779023412829776351122887 / 47710141406323948621630045458629650126552469564570) * hr11 +
    (135653701 / 643465735) * hr12 +
    (47476918196315572686456067320176823 / 126319803426604570923047672782029427909512532988870) * hr13 +
    (214471585 / 988698602) * hr14 +
    (92056333 / 424373083) * hr15 +
    (70764339 / 326218520) * hr16 +
    (196337735 / 905102856) * hr17 +
    (867236355055009 / 287985630349853887423272601427280) * hr18 +
    (56932771 / 524911970) * hr19 +
    (1130020159740191 / 32233245107962141521516106190924448) * hr20 +
    (21637462891093263110170585 / 382960105484665428882410545163764463215452) * hr21 +
    (1070591 / 175339092) * hr22 +
    (202708877 / 934473363) * hr23 +
    (47348631 / 436547576) * hr24 +
    (286842675612749741365005907 / 3396704903848021446557091093640794336949128) * hr25 +
    (15634603529938363594312159 / 585584148785549185596708101739322249362375) * hr26 +
    (26478810 / 628003763) * hr27 +
    (69525979 / 824481471) * hr28 +
    (38252261942127697 / 1450614656393864097327516221217750) * hr29 +
    (59645564 / 2427044855531387286216125) * hr30 +
    (481225409 / 832043875) * hr31 +
    (210114449 / 968612518) * hr32 +
    (128786995 / 629114743) * hr33 +
    (90695796 / 443042113) * hr34 +
    (90695796 / 443042113) * hr35 +
    (90695796 / 443042113) * hr36 +
    (210114449 / 968612518) * hr37 +
    (481225409 / 832043875) * hr38 +
    (76444339 / 373424822) * hr39 +
    (69828995 / 526628913) * hr40 +
    (89382421 / 706634182) * hr41 +
    (191599327 / 447933662) * hr42 +
    (150603265 / 471698223) * hr43 +
    (109231755 / 863557856) * hr44 +
    (15596449591 / 507021257592245713875346750) * hRemainder +
    (1 / 330602394444960519) * hCutoff +
    (2016146031 / 357060094043267133370179250) * hsurplus0 +
    (6522242547185438772243152 / 76933743927972587940100476073699947075375) * hsurplus5 +
    (1434142342028285878430289620757106183 / 6762165332165264257128381146672576579127596645004384) * hsurplus11 +
    (175097330823799026114479509 / 789361326150989285034459243048014371175280) * hsurplus12 +
    (14964667544239132327129 / 10021129365033265646447691305926462920720) * hsurplus13 +
    (64051997 / 53454240673366578225789840) * hsurplus15 +
    (2539971715 / 45615179578111806543652464) * hsurplus16 +
    (675831789658185309784151341584091961390713 / 22272675657863659421426588958045290379477068580963605399412) * hsurplus20 +
    (29957198706826840215422846285828099 / 1058043418205817414020109895257286999346735600692488) * hsurplus21 +
    (3022783195799627998824090679879054 / 53644808931665828453736212053294896299702194672625) * hsurplus24 +
    (2016146031 / 357060094043267133370179250) * hsurplus27 +
    (15596449591 / 507021257592245713875346750) * hsurplus32 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell063 : Range (1 / 100) (41 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (51 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (1 / 600) 0 (23 / 2800) (563 / 112000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-51 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-51 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 29) - P (t 30) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 29)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 30) - P (t 31) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 30)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 31) - P (t 32) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 31)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr5 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr6 : P (t 33) - P (t 34) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 33)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 35) - P (t 36) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 35)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 37) - P (t 38) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 37)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc11 : windowLev s (t 29) ≤ rectangleMix θ η (11 / 1560) (401 / 62400) (11 / 1560) (401 / 62400) := by
    have he : t 29 = (1 / 4) + 0 * s + (-65 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-65 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨7, 79⟩) (B := ⟨11, 1559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨267, 3199⟩) (B := ⟨401, 62399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨7, 79⟩) (B := ⟨11, 1559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨267, 3199⟩) (B := ⟨401, 62399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr11 : P (t 29) ≤ windowLev s (t 29) := by
    exact profile_le_windowLev (t := t 29) hP h420 hs₁ hs₂ ha.le hex
  have hc12 : windowLev s (t 30) ≤ rectangleMix θ η (29 / 5200) (1399 / 280000) (29 / 5200) (1399 / 280000) := by
    have he : t 30 = (1 / 4) + 0 * s + (-69 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-69 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨31, 399⟩) (B := ⟨29, 5199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1171, 15999⟩) (B := ⟨1399, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨31, 399⟩) (B := ⟨29, 5199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1171, 15999⟩) (B := ⟨1399, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr12 : P (t 30) ≤ windowLev s (t 30) := by
    exact profile_le_windowLev (t := t 30) hP h420 hs₁ hs₂ ha.le hex
  have hc13 : windowLev s (t 38) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 38 = (1 / 4) + 0 * s + (-101 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-101 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr13 : P (t 38) ≤ windowLev s (t 38) := by
    exact profile_le_windowLev (t := t 38) hP h420 hs₁ hs₂ ha.le hex
  have hr14 : (P (t 26) - P (t 27)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr15 : (P (t 27) - P (t 28)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr16 : (P (t 29) - P (t 30)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 29)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 29) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 0) - P (t 1)) + (P (t 25) - P (t 26)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 0)) (v := (t 25))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 0) + windowMass P a (t 25) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 1) - P (t 3)) + (P (t 28) - P (t 30)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      2 1 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr19 : (P (t 0) - P (t 4)) + (P (t 26) - P (t 30)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      4 0 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hr20 : (P (t 0) - P (t 6)) + (P (t 23) - P (t 29)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 0 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr21 : (P (t 3) - P (t 9)) + (P (t 20) - P (t 26)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 3 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr22 : (P (t 4) - P (t 10)) + (P (t 19) - P (t 25)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 4 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr23 : (P (t 6) - P (t 12)) + (P (t 17) - P (t 23)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 6 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr24 : (P (t 9) - P (t 15)) + (P (t 14) - P (t 20)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      6 9 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr25 : (P (t 0) - P (t 7)) + (P (t 22) - P (t 29)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 0 22 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr26 : (P (t 7) - P (t 14)) + (P (t 15) - P (t 22)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 7 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr27 : (P (t 10) - P (t 17)) + (P (t 12) - P (t 19)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 10 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (305959939 / 684736686) * (max 0 (s - τ)) +
      (219068957 / 490275139) * (windowLev s (t 29)) +
      (378776747 / 684736686) * (windowLev s (t 30)) +
      (19 / 335709373907049354) * (windowLev s (t 38)) +
      (1451565969786830533309 / 192025761874832230488) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (305959939 / 684736686) * (max 0 (s - τ)) +
        (219068957 / 490275139) * (windowLev s (t 29)) +
        (378776747 / 684736686) * (windowLev s (t 30)) +
        (19 / 335709373907049354) * (windowLev s (t 38)) +
        (1451565969786830533309 / 192025761874832230488) * a ≤
        (305959939 / 684736686) * (rectangleMix θ η (1 / 600) 0 (23 / 2800) (563 / 112000)) +
        (219068957 / 490275139) * (rectangleMix θ η (11 / 1560) (401 / 62400) (11 / 1560) (401 / 62400)) +
        (378776747 / 684736686) * (rectangleMix θ η (29 / 5200) (1399 / 280000) (29 / 5200) (1399 / 280000)) +
        (19 / 335709373907049354) * (rectangleMix θ η 0 0 0 0) +
        (1451565969786830533309 / 192025761874832230488) * a := by
          linarith only [hc0, hc11, hc12, hc13]
      _ = rectangleMix θ η (2378412116756805336767 / 28803864281224834573200) (82759078083272751116751 / 995689135647278232160000) (11492518477699867750801 / 134418033312382561341600) (163919906462921714599873 / 1920257618748322304880000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (305959939 / 684736686) * hr0 +
    (378776747 / 684736686) * hr1 +
    (19 / 335709373907049354) * hr2 +
    (19 / 335709373907049354) * hr3 +
    (19 / 335709373907049354) * hr4 +
    (19 / 335709373907049354) * hr5 +
    (19 / 335709373907049354) * hr6 +
    (19 / 335709373907049354) * hr7 +
    (19 / 335709373907049354) * hr8 +
    (19 / 335709373907049354) * hr9 +
    (19 / 335709373907049354) * hr10 +
    (219068957 / 490275139) * hr11 +
    (378776747 / 684736686) * hr12 +
    (19 / 335709373907049354) * hr13 +
    (1 / 4) * hr14 +
    (1 / 4) * hr15 +
    (18204202 / 342368343) * hr16 +
    (1 / 4) * hr17 +
    (1 / 4) * hr18 +
    (1 / 4) * hr19 +
    (1 / 4) * hr20 +
    (1 / 4) * hr21 +
    (1 / 4) * hr22 +
    (1 / 4) * hr23 +
    (1 / 4) * hr24 +
    (1 / 4) * hr25 +
    (1 / 4) * hr26 +
    (1 / 4) * hr27 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell064 : Range (41 / 4000) (21 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (49 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (173 / 48000) (13 / 24000) (1137 / 112000) (397 / 56000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-49 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-49 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 28) ≤ rectangleMix θ η (2251 / 312000) (1031 / 156000) (2251 / 312000) (1031 / 156000) := by
    have he : t 28 = (1 / 4) + 0 * s + (-63 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-63 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1417, 15999⟩) (B := ⟨2251, 311999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨677, 7999⟩) (B := ⟨1031, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1417, 15999⟩) (B := ⟨2251, 311999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨677, 7999⟩) (B := ⟨1031, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 28) ≤ windowLev s (t 28) := by
    exact profile_le_windowLev (t := t 28) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 29) ≤ rectangleMix θ η (8289 / 1456000) (717 / 140000) (8289 / 1456000) (717 / 140000) := by
    have he : t 29 = (1 / 4) + 0 * s + (-67 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-67 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1253, 15999⟩) (B := ⟨8289, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨593, 7999⟩) (B := ⟨717, 139999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1253, 15999⟩) (B := ⟨8289, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨593, 7999⟩) (B := ⟨717, 139999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 29) ≤ windowLev s (t 29) := by
    exact profile_le_windowLev (t := t 29) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 28) - P (t 29)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 28)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 28) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 7)) + (P (t 21) - P (t 28)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 0 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 7) - P (t 14)) + (P (t 14) - P (t 21)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      7 7 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (4 / 11) * (max 0 (s - τ)) +
      (4 / 11) * (windowLev s (t 28)) +
      (7 / 11) * (windowLev s (t 29)) +
      (1050 / 143) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (4 / 11) * (max 0 (s - τ)) +
        (4 / 11) * (windowLev s (t 28)) +
        (7 / 11) * (windowLev s (t 29)) +
        (1050 / 143) * a ≤
        (4 / 11) * (rectangleMix θ η (173 / 48000) (13 / 24000) (1137 / 112000) (397 / 56000)) +
        (4 / 11) * (rectangleMix θ η (2251 / 312000) (1031 / 156000) (2251 / 312000) (1031 / 156000)) +
        (7 / 11) * (rectangleMix θ η (8289 / 1456000) (717 / 140000) (8289 / 1456000) (717 / 140000)) +
        (1050 / 143) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (568471 / 6864000) (711773 / 8580000) (4093697 / 48048000) (5125411 / 60060000) := by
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
    1 * hr6 + hcost

theorem windowBatch12 : Range (77 / 8000) (21 / 2000) :=
  (Range.join
    (Range.join
      windowCell060
      windowCell061)
    (Range.join
      windowCell062
      (Range.join
        windowCell063
        windowCell064)))

end Erdos361.Row22
