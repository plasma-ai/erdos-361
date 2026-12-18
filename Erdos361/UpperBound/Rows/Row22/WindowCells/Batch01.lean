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
theorem windowCell005 : Range (857 / 228000) (697 / 182400) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (141 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (6847 / 2128000) (1727 / 1702400) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-141 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-141 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 82) ≤ rectangleMix θ η (246187 / 47880000) (9247 / 1945600) (246187 / 47880000) (9247 / 1945600) := by
    have he : t 82 = (1 / 4) + 0 * s + (-187 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-187 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨67741, 911999⟩) (B := ⟨246187, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨52061, 729599⟩) (B := ⟨9247, 1945599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨67741, 911999⟩) (B := ⟨246187, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨52061, 729599⟩) (B := ⟨9247, 1945599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 82) ≤ windowLev s (t 82) := by
    exact profile_le_windowLev (t := t 82) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 20)) + (P (t 62) - P (t 82)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 62 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr3 : (P (t 20) - P (t 40)) + (P (t 42) - P (t 62)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 20 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr4 : (P (t 0) - P (t 21)) + (P (t 61) - P (t 82)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 0 61 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 21) - P (t 42)) + (P (t 40) - P (t 61)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 21 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 82)) +
      (41 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 82)) +
        (41 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 (6847 / 2128000) (1727 / 1702400)) +
        1 * (rectangleMix θ η (246187 / 47880000) (9247 / 1945600) (246187 / 47880000) (9247 / 1945600)) +
        (41 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (983893 / 11970000) (484973 / 5836800) (8179259 / 95760000) (3436259 / 40857600) := by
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
theorem windowCell006 : Range (697 / 182400) (1771 / 456000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (139 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (14939 / 5107200) (9617 / 12768000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-139 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-139 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr2 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr3 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr4 : P (t 41) - P (t 42) ≤ P (t 40) - P (t 41) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 40
  have hr5 : P (t 60) - P (t 61) ≤ P (t 59) - P (t 60) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 59
  have hr6 : P (t 61) - P (t 62) ≤ P (t 60) - P (t 61) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 60
  have hc7 : windowLev s (t 80) ≤ rectangleMix θ η (52337 / 9484800) (492143 / 95760000) (52337 / 9484800) (492143 / 95760000) := by
    have he : t 80 = (1 / 4) + 0 * s + (-181 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-181 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨56243, 729599⟩) (B := ⟨52337, 9484799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨135449, 1823999⟩) (B := ⟨492143, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨56243, 729599⟩) (B := ⟨52337, 9484799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨135449, 1823999⟩) (B := ⟨492143, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 80) ≤ windowLev s (t 80) := by
    exact profile_le_windowLev (t := t 80) hP h420 hs₁ hs₂ ha.le hex
  have hc8 : windowLev s (t 81) ≤ rectangleMix θ η (38357 / 7660800) (13513 / 2918400) (38357 / 7660800) (13513 / 2918400) := by
    have he : t 81 = (1 / 4) + 0 * s + (-185 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-185 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨10691, 145919⟩) (B := ⟨38357, 7660799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨25673, 364799⟩) (B := ⟨13513, 2918399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨10691, 145919⟩) (B := ⟨38357, 7660799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨25673, 364799⟩) (B := ⟨13513, 2918399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 81) ≤ windowLev s (t 81) := by
    exact profile_le_windowLev (t := t 81) hP h420 hs₁ hs₂ ha.le hex
  have hr9 : (P (t 23) - P (t 40)) + (P (t 42) - P (t 59)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 23 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr10 : (P (t 0) - P (t 19)) + (P (t 62) - P (t 81)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 62 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 20) - P (t 39)) + (P (t 42) - P (t 61)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 20 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 22) - P (t 41)) + (P (t 40) - P (t 59)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 22 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 0) - P (t 21)) + (P (t 59) - P (t 80)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 0 59 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 18) - P (t 39)) + (P (t 41) - P (t 62)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 18 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 20) - P (t 41)) + (P (t 39) - P (t 60)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 20 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (5 / 9) * (windowLev s (t 80)) +
      (4 / 9) * (windowLev s (t 81)) +
      (181 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (5 / 9) * (windowLev s (t 80)) +
        (4 / 9) * (windowLev s (t 81)) +
        (181 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (14939 / 5107200) (9617 / 12768000)) +
        (5 / 9) * (rectangleMix θ η (52337 / 9484800) (492143 / 95760000) (52337 / 9484800) (492143 / 95760000)) +
        (4 / 9) * (rectangleMix θ η (38357 / 7660800) (13513 / 2918400) (38357 / 7660800) (13513 / 2918400)) +
        (181 / 9) * a := by
          linarith only [hc0, hc7, hc8]
      _ = rectangleMix θ η (147247957 / 1792627200) (11448001 / 137894400) (76245773 / 896313600) (57759323 / 689472000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (2 / 9) * hr1 +
    (8 / 27) * hr2 +
    (1 / 27) * hr3 +
    (5 / 27) * hr4 +
    (8 / 27) * hr5 +
    (2 / 9) * hr6 +
    (5 / 9) * hr7 +
    (4 / 9) * hr8 +
    (1 / 27) * hr9 +
    (4 / 9) * hr10 +
    (4 / 27) * hr11 +
    (2 / 9) * hr12 +
    (5 / 9) * hr13 +
    (2 / 9) * hr14 +
    (10 / 27) * hr15 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell007 : Range (1771 / 456000) (3599 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (137 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (34411 / 12768000) (14159 / 25536000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-137 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-137 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 38) - P (t 39) ≤ P (t 37) - P (t 38) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 37
  have hr2 : P (t 39) - P (t 40) ≤ P (t 38) - P (t 39) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 38
  have hr3 : P (t 40) - P (t 41) ≤ P (t 39) - P (t 40) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 39
  have hr4 : P (t 41) - P (t 42) ≤ P (t 40) - P (t 41) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 40
  have hc5 : windowLev s (t 79) ≤ rectangleMix θ η (516937 / 95760000) (962453 / 191520000) (516937 / 95760000) (962453 / 191520000) := by
    have he : t 79 = (1 / 4) + 0 * s + (-179 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-179 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨138991, 1823999⟩) (B := ⟨516937, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨267779, 3647999⟩) (B := ⟨962453, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨138991, 1823999⟩) (B := ⟨516937, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨267779, 3647999⟩) (B := ⟨962453, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr5 : P (t 79) ≤ windowLev s (t 79) := by
    exact profile_le_windowLev (t := t 79) hP h420 hs₁ hs₂ ha.le hex
  have hc6 : windowLev s (t 80) ≤ rectangleMix θ η (155783 / 31920000) (131783 / 29184000) (155783 / 31920000) (131783 / 29184000) := by
    have he : t 80 = (1 / 4) + 0 * s + (-183 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-183 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨43969, 607999⟩) (B := ⟨155783, 31919999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨84461, 1215999⟩) (B := ⟨131783, 29183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨43969, 607999⟩) (B := ⟨155783, 31919999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨84461, 1215999⟩) (B := ⟨131783, 29183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 80) ≤ windowLev s (t 80) := by
    exact profile_le_windowLev (t := t 80) hP h420 hs₁ hs₂ ha.le hex
  have hr7 : (P (t 0) - P (t 19)) + (P (t 61) - P (t 80)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 61 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 19) - P (t 38)) + (P (t 42) - P (t 61)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr9 : (P (t 0) - P (t 21)) + (P (t 58) - P (t 79)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 0 58 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr10 : (P (t 21) - P (t 42)) + (P (t 37) - P (t 58)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 21 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (4 / 9) * (windowLev s (t 79)) +
      (5 / 9) * (windowLev s (t 80)) +
      (179 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (4 / 9) * (windowLev s (t 79)) +
        (5 / 9) * (windowLev s (t 80)) +
        (179 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (34411 / 12768000) (14159 / 25536000)) +
        (4 / 9) * (rectangleMix θ η (516937 / 95760000) (962453 / 191520000) (516937 / 95760000) (962453 / 191520000)) +
        (5 / 9) * (rectangleMix θ η (155783 / 31920000) (131783 / 29184000) (155783 / 31920000) (131783 / 29184000)) +
        (179 / 9) * a := by
          linarith only [hc0, hc5, hc6]
      _ = rectangleMix θ η (70976383 / 861840000) (2295365627 / 27578880000) (146598251 / 1723680000) (2310657347 / 27578880000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (4 / 9) * hr1 +
    (1 / 3) * hr2 +
    (2 / 9) * hr3 +
    (1 / 9) * hr4 +
    (4 / 9) * hr5 +
    (5 / 9) * hr6 +
    (5 / 9) * hr7 +
    (5 / 9) * hr8 +
    (4 / 9) * hr9 +
    (4 / 9) * hr10 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell008 : Range (3599 / 912000) (457 / 114000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (135 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (4303 / 1702400) (89 / 212800) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-135 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-135 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 39) - P (t 40) ≤ P (t 38) - P (t 39) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 38
  have hr2 : P (t 40) - P (t 41) ≤ P (t 39) - P (t 40) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 39
  have hr3 : P (t 59) - P (t 60) ≤ P (t 58) - P (t 59) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 58
  have hr4 : P (t 60) - P (t 61) ≤ P (t 59) - P (t 60) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 59
  have hc5 : windowLev s (t 78) ≤ rectangleMix θ η (337613 / 63840000) (39259 / 7980000) (337613 / 63840000) (39259 / 7980000) := by
    have he : t 78 = (1 / 4) + 0 * s + (-177 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-177 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨91659, 1215999⟩) (B := ⟨337613, 63839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨11037, 151999⟩) (B := ⟨39259, 7979999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨91659, 1215999⟩) (B := ⟨337613, 63839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨11037, 151999⟩) (B := ⟨39259, 7979999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr5 : P (t 78) ≤ windowLev s (t 78) := by
    exact profile_le_windowLev (t := t 78) hP h420 hs₁ hs₂ ha.le hex
  have hc6 : windowLev s (t 79) ≤ rectangleMix θ η (912067 / 191520000) (5361 / 1216000) (912067 / 191520000) (5361 / 1216000) := by
    have he : t 79 = (1 / 4) + 0 * s + (-181 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-181 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨260581, 3647999⟩) (B := ⟨912067, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨31283, 455999⟩) (B := ⟨5361, 1215999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨260581, 3647999⟩) (B := ⟨912067, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨31283, 455999⟩) (B := ⟨5361, 1215999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 79) ≤ windowLev s (t 79) := by
    exact profile_le_windowLev (t := t 79) hP h420 hs₁ hs₂ ha.le hex
  have hr7 : (P (t 0) - P (t 18)) + (P (t 61) - P (t 79)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 0 61 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr8 : (P (t 20) - P (t 38)) + (P (t 41) - P (t 59)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 20 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr9 : (P (t 0) - P (t 20)) + (P (t 58) - P (t 78)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 58 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr10 : (P (t 18) - P (t 38)) + (P (t 40) - P (t 60)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 18 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr11 : (P (t 20) - P (t 40)) + (P (t 38) - P (t 58)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 20 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (7 / 9) * (windowLev s (t 78)) +
      (2 / 9) * (windowLev s (t 79)) +
      (176 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (7 / 9) * (windowLev s (t 78)) +
        (2 / 9) * (windowLev s (t 79)) +
        (176 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (4303 / 1702400) (89 / 212800)) +
        (7 / 9) * (rectangleMix θ η (337613 / 63840000) (39259 / 7980000) (337613 / 63840000) (39259 / 7980000)) +
        (2 / 9) * (rectangleMix θ η (912067 / 191520000) (5361 / 1216000) (912067 / 191520000) (5361 / 1216000)) +
        (176 / 9) * a := by
          linarith only [hc0, hc5, hc6]
      _ = rectangleMix θ η (141933047 / 1723680000) (758783 / 9120000) (292579669 / 3447360000) (5338181 / 63840000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 9) * hr1 +
    (2 / 9) * hr2 +
    (2 / 9) * hr3 +
    (2 / 9) * hr4 +
    (7 / 9) * hr5 +
    (2 / 9) * hr6 +
    (2 / 9) * hr7 +
    (2 / 9) * hr8 +
    (7 / 9) * hr9 +
    (2 / 9) * hr10 +
    (5 / 9) * hr11 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell009 : Range (457 / 114000) (3713 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (133 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (407 / 168000) (463 / 1344000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-133 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-133 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 77) ≤ rectangleMix θ η (4967 / 957600) (36943 / 7660800) (4967 / 957600) (36943 / 7660800) := by
    have he : t 77 = (1 / 4) + 0 * s + (-175 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-175 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1361, 18239⟩) (B := ⟨4967, 957599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨10489, 145919⟩) (B := ⟨36943, 7660799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1361, 18239⟩) (B := ⟨4967, 957599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨10489, 145919⟩) (B := ⟨36943, 7660799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 77) ≤ windowLev s (t 77) := by
    exact profile_le_windowLev (t := t 77) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 19)) + (P (t 58) - P (t 77)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 58 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 19) - P (t 38)) + (P (t 39) - P (t 58)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 20) - P (t 39)) + (P (t 38) - P (t 57)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 20 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 0) - P (t 20)) + (P (t 57) - P (t 77)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 57 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 77)) +
      (77 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 77)) +
        (77 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 (407 / 168000) (463 / 1344000)) +
        1 * (rectangleMix θ η (4967 / 957600) (36943 / 7660800) (4967 / 957600) (36943 / 7660800)) +
        (77 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (788639 / 9576000) (6373351 / 76608000) (405919 / 4788000) (3199871 / 38304000) := by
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

theorem windowBatch01 : Range (857 / 228000) (3713 / 912000) :=
  (Range.join
    (Range.join
      windowCell005
      windowCell006)
    (Range.join
      windowCell007
      (Range.join
        windowCell008
        windowCell009)))

end Erdos361.Row22
