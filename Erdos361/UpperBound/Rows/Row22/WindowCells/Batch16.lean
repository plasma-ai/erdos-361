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
theorem windowCell080 : Range (107 / 8000) (43 / 3200) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (41 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-41 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-41 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr2 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr3 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr4 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr5 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hc6 : windowLev s (t 23) ≤ rectangleMix θ η (2437 / 416000) (6691 / 1164800) (2437 / 416000) (6691 / 1164800) := by
    have he : t 23 = (1 / 4) + 0 * s + (-51 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-51 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2543, 31999⟩) (B := ⟨2437, 415999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1007, 12799⟩) (B := ⟨6691, 1164799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2543, 31999⟩) (B := ⟨2437, 415999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1007, 12799⟩) (B := ⟨6691, 1164799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 23) ≤ windowLev s (t 23) := by
    exact profile_le_windowLev (t := t 23) hP h420 hs₁ hs₂ ha.le hex
  have hc7 : windowLev s (t 24) ≤ rectangleMix θ η (423 / 102400) (167 / 40960) (423 / 102400) (167 / 40960) := by
    have he : t 24 = (1 / 4) + 0 * s + (-55 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-55 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨423, 6399⟩) (B := ⟨423, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨167, 2559⟩) (B := ⟨167, 40959⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨423, 6399⟩) (B := ⟨423, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨167, 2559⟩) (B := ⟨167, 40959⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 24) ≤ windowLev s (t 24) := by
    exact profile_le_windowLev (t := t 24) hP h420 hs₁ hs₂ ha.le hex
  have hr8 : (P (t 0) - P (t 3)) + (P (t 21) - P (t 24)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      3 0 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr9 : (P (t 5) - P (t 8)) + (P (t 16) - P (t 19)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      3 5 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr10 : (P (t 10) - P (t 13)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      3 10 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 0) - P (t 5)) + (P (t 18) - P (t 23)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 3) - P (t 8)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 3 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 5) - P (t 10)) + (P (t 13) - P (t 18)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 8) - P (t 13)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 8 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 9) - P (t 14)) + (P (t 9) - P (t 14)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 9 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (9 / 11) * (windowLev s (t 23)) +
      (2 / 11) * (windowLev s (t 24)) +
      (255 / 44) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (9 / 11) * (windowLev s (t 23)) +
        (2 / 11) * (windowLev s (t 24)) +
        (255 / 44) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (9 / 11) * (rectangleMix θ η (2437 / 416000) (6691 / 1164800) (2437 / 416000) (6691 / 1164800)) +
        (2 / 11) * (rectangleMix θ η (423 / 102400) (167 / 40960) (423 / 102400) (167 / 40960)) +
        (255 / 44) * a := by
          linarith only [hc0, hc6, hc7]
      _ = rectangleMix θ η (3040599 / 36608000) (776387 / 9318400) (3040599 / 36608000) (776387 / 9318400) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 11) * hr1 +
    (2 / 11) * hr2 +
    (2 / 11) * hr3 +
    (2 / 11) * hr4 +
    (2 / 11) * hr5 +
    (9 / 11) * hr6 +
    (2 / 11) * hr7 +
    (2 / 11) * hr8 +
    (2 / 11) * hr9 +
    (1 / 11) * hr10 +
    (9 / 11) * hr11 +
    (2 / 11) * hr12 +
    (7 / 11) * hr13 +
    (4 / 11) * hr14 +
    (1 / 22) * hr15 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell081 : Range (43 / 3200) (27 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (39 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (421 / 89600) (229 / 56000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-39 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-39 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr2 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr3 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr4 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr5 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr6 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr7 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr8 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr9 : P (t 16) - P (t 17) ≤ P (t 15) - P (t 16) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 15
  have hr10 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr11 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hc12 : windowLev s (t 22) ≤ rectangleMix θ η (1679 / 249600) (1031 / 156000) (1679 / 249600) (1031 / 156000) := by
    have he : t 22 = (1 / 4) + 0 * s + (-49 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-49 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1093, 12799⟩) (B := ⟨1679, 249599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨677, 7999⟩) (B := ⟨1031, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1093, 12799⟩) (B := ⟨1679, 249599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨677, 7999⟩) (B := ⟨1031, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr12 : P (t 22) ≤ windowLev s (t 22) := by
    exact profile_le_windowLev (t := t 22) hP h420 hs₁ hs₂ ha.le hex
  have hc13 : windowLev s (t 23) ≤ rectangleMix θ η (3247 / 672000) (907 / 192000) (3247 / 672000) (907 / 192000) := by
    have he : t 23 = (1 / 4) + 0 * s + (-53 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-53 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨921, 12799⟩) (B := ⟨3247, 671999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨569, 7999⟩) (B := ⟨907, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨921, 12799⟩) (B := ⟨3247, 671999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨569, 7999⟩) (B := ⟨907, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr13 : P (t 23) ≤ windowLev s (t 23) := by
    exact profile_le_windowLev (t := t 23) hP h420 hs₁ hs₂ ha.le hex
  have hr14 : (P (t 0) - P (t 3)) + (P (t 20) - P (t 23)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      3 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 0) - P (t 5)) + (P (t 17) - P (t 22)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 3) - P (t 8)) + (P (t 14) - P (t 19)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 3 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 4) - P (t 9)) + (P (t 13) - P (t 18)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 4 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 5) - P (t 10)) + (P (t 12) - P (t 17)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr19 : (P (t 7) - P (t 12)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 7 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr20 : (P (t 8) - P (t 13)) + (P (t 9) - P (t 14)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 8 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (19 / 25) * (windowLev s (t 22)) +
      (6 / 25) * (windowLev s (t 23)) +
      (139 / 25) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (19 / 25) * (windowLev s (t 22)) +
        (6 / 25) * (windowLev s (t 23)) +
        (139 / 25) * a ≤
        1 * (rectangleMix θ η 0 0 (421 / 89600) (229 / 56000)) +
        (19 / 25) * (rectangleMix θ η (1679 / 249600) (1031 / 156000) (1679 / 249600) (1031 / 156000)) +
        (6 / 25) * (rectangleMix θ η (3247 / 672000) (907 / 192000) (3247 / 672000) (907 / 192000)) +
        (139 / 25) * a := by
          linarith only [hc0, hc12, hc13]
      _ = rectangleMix θ η (17687011 / 218400000) (2533957 / 31200000) (37426397 / 436800000) (18630799 / 218400000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (6 / 25) * hr1 +
    (3 / 25) * hr2 +
    (4 / 25) * hr3 +
    (6 / 25) * hr4 +
    (6 / 25) * hr5 +
    (3 / 25) * hr6 +
    (2 / 25) * hr7 +
    (6 / 25) * hr8 +
    (3 / 25) * hr9 +
    (6 / 25) * hr10 +
    (6 / 25) * hr11 +
    (19 / 25) * hr12 +
    (6 / 25) * hr13 +
    (6 / 25) * hr14 +
    (19 / 25) * hr15 +
    (6 / 25) * hr16 +
    (6 / 25) * hr17 +
    (2 / 5) * hr18 +
    (7 / 25) * hr19 +
    (4 / 25) * hr20 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell082 : Range (27 / 2000) (7 / 500) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (39 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (229 / 56000) 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-39 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-39 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 3) - P (t 4) ≤ P (t 2) - P (t 3) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 2
  have hr2 : P (t 4) - P (t 5) ≤ P (t 3) - P (t 4) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 3
  have hr3 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr4 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr5 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr6 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr7 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr8 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr9 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr10 : P (t 16) - P (t 17) ≤ P (t 15) - P (t 16) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 15
  have hr11 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr12 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hc13 : windowLev s (t 22) ≤ rectangleMix θ η (1031 / 156000) (1041 / 182000) (1031 / 156000) (1041 / 182000) := by
    have he : t 22 = (1 / 4) + 0 * s + (-49 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-49 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨677, 7999⟩) (B := ⟨1031, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨157, 1999⟩) (B := ⟨1041, 181999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨677, 7999⟩) (B := ⟨1031, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨157, 1999⟩) (B := ⟨1041, 181999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr13 : P (t 22) ≤ windowLev s (t 22) := by
    exact profile_le_windowLev (t := t 22) hP h420 hs₁ hs₂ ha.le hex
  have hc14 : windowLev s (t 23) ≤ rectangleMix θ η (907 / 192000) (129 / 32000) (907 / 192000) (129 / 32000) := by
    have he : t 23 = (1 / 4) + 0 * s + (-53 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-53 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨569, 7999⟩) (B := ⟨907, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨129, 1999⟩) (B := ⟨129, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨569, 7999⟩) (B := ⟨907, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨129, 1999⟩) (B := ⟨129, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr14 : P (t 23) ≤ windowLev s (t 23) := by
    exact profile_le_windowLev (t := t 23) hP h420 hs₁ hs₂ ha.le hex
  have hr15 : (P (t 0) - P (t 3)) + (P (t 20) - P (t 23)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      3 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 0) - P (t 5)) + (P (t 17) - P (t 22)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 2) - P (t 7)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 2 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 3) - P (t 8)) + (P (t 14) - P (t 19)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 3 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr19 : (P (t 5) - P (t 10)) + (P (t 12) - P (t 17)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr20 : (P (t 7) - P (t 12)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 7 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (1373 / 1300) * (max 0 (s - τ)) +
      (19 / 25) * (windowLev s (t 22)) +
      (6 / 25) * (windowLev s (t 23)) +
      (139 / 25) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (1373 / 1300) * (max 0 (s - τ)) +
        (19 / 25) * (windowLev s (t 22)) +
        (6 / 25) * (windowLev s (t 23)) +
        (139 / 25) * a ≤
        (1373 / 1300) * (rectangleMix θ η 0 0 (229 / 56000) 0) +
        (19 / 25) * (rectangleMix θ η (1031 / 156000) (1041 / 182000) (1031 / 156000) (1041 / 182000)) +
        (6 / 25) * (rectangleMix θ η (907 / 192000) (129 / 32000) (907 / 192000) (129 / 32000)) +
        (139 / 25) * a := by
          linarith only [hc0, hc13, hc14]
      _ = rectangleMix θ η (2533957 / 31200000) (121073 / 1456000) (373619 / 4368000) (121073 / 1456000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (1373 / 1300) * hr0 +
    (2 / 25) * hr1 +
    (4 / 25) * hr2 +
    (6 / 25) * hr3 +
    (3 / 25) * hr4 +
    (6 / 25) * hr5 +
    (6 / 25) * hr6 +
    (6 / 25) * hr7 +
    (3 / 25) * hr8 +
    (6 / 25) * hr9 +
    (3 / 25) * hr10 +
    (2 / 25) * hr11 +
    (4 / 25) * hr12 +
    (19 / 25) * hr13 +
    (6 / 25) * hr14 +
    (6 / 25) * hr15 +
    (19 / 25) * hr16 +
    (2 / 25) * hr17 +
    (6 / 25) * hr18 +
    (14 / 25) * hr19 +
    (11 / 25) * hr20 +
    (73 / 1300) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell083 : Range (7 / 500) (449 / 32000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (39 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-39 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-39 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 3) - P (t 4) ≤ P (t 2) - P (t 3) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 2
  have hr2 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr3 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr4 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr5 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr6 : P (t 13) - P (t 14) ≤ P (t 12) - P (t 13) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 12
  have hr7 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr8 : P (t 16) - P (t 17) ≤ P (t 15) - P (t 16) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 15
  have hr9 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hc10 : windowLev s (t 21) ≤ rectangleMix θ η (69 / 8800) (4383 / 563200) (69 / 8800) (4383 / 563200) := by
    have he : t 21 = (1 / 4) + 0 * s + (-45 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-45 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨37, 399⟩) (B := ⟨69, 8799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2359, 25599⟩) (B := ⟨4383, 563199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨37, 399⟩) (B := ⟨69, 8799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2359, 25599⟩) (B := ⟨4383, 563199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr10 : P (t 21) ≤ windowLev s (t 21) := by
    exact profile_le_windowLev (t := t 21) hP h420 hs₁ hs₂ ha.le hex
  have hc11 : windowLev s (t 22) ≤ rectangleMix θ η (1041 / 182000) (65987 / 11648000) (1041 / 182000) (65987 / 11648000) := by
    have he : t 22 = (1 / 4) + 0 * s + (-49 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-49 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨157, 1999⟩) (B := ⟨1041, 181999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨9999, 127999⟩) (B := ⟨65987, 11647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨157, 1999⟩) (B := ⟨1041, 181999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨9999, 127999⟩) (B := ⟨65987, 11647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr11 : P (t 22) ≤ windowLev s (t 22) := by
    exact profile_le_windowLev (t := t 22) hP h420 hs₁ hs₂ ha.le hex
  have hc12 : windowLev s (t 23) ≤ rectangleMix θ η (129 / 32000) (8203 / 2048000) (129 / 32000) (8203 / 2048000) := by
    have he : t 23 = (1 / 4) + 0 * s + (-53 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-53 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨129, 1999⟩) (B := ⟨129, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨8203, 127999⟩) (B := ⟨8203, 2047999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨129, 1999⟩) (B := ⟨129, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨8203, 127999⟩) (B := ⟨8203, 2047999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr12 : P (t 23) ≤ windowLev s (t 23) := by
    exact profile_le_windowLev (t := t 23) hP h420 hs₁ hs₂ ha.le hex
  have hr13 : (P (t 0) - P (t 1)) + (P (t 19) - P (t 20)) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 0)) (v := (t 19))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inr (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 0) + windowMass P a (t 19) ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 0) - P (t 3)) + (P (t 20) - P (t 23)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      3 0 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 0) - P (t 5)) + (P (t 17) - P (t 22)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 1) - P (t 6)) + (P (t 16) - P (t 21)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 1 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 2) - P (t 7)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 2 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 3) - P (t 8)) + (P (t 14) - P (t 19)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 3 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr19 : (P (t 4) - P (t 9)) + (P (t 13) - P (t 18)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 4 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr20 : (P (t 5) - P (t 10)) + (P (t 12) - P (t 17)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 5 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr21 : (P (t 6) - P (t 11)) + (P (t 11) - P (t 16)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 6 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr22 : (P (t 7) - P (t 12)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 7 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr23 : (P (t 8) - P (t 13)) + (P (t 9) - P (t 14)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 8 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (14 / 41) * (windowLev s (t 21)) +
      (11 / 41) * (windowLev s (t 22)) +
      (16 / 41) * (windowLev s (t 23)) +
      (2945 / 533) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (14 / 41) * (windowLev s (t 21)) +
        (11 / 41) * (windowLev s (t 22)) +
        (16 / 41) * (windowLev s (t 23)) +
        (2945 / 533) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (14 / 41) * (rectangleMix θ η (69 / 8800) (4383 / 563200) (69 / 8800) (4383 / 563200)) +
        (11 / 41) * (rectangleMix θ η (1041 / 182000) (65987 / 11648000) (1041 / 182000) (65987 / 11648000)) +
        (16 / 41) * (rectangleMix θ η (129 / 32000) (8203 / 2048000) (129 / 32000) (8203 / 2048000)) +
        (2945 / 533) * a := by
          linarith only [hc0, hc10, hc11, hc12]
      _ = rectangleMix θ η (272971 / 3283280) (17497017 / 210129920) (272971 / 3283280) (17497017 / 210129920) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (2 / 41) * hr1 +
    (2 / 41) * hr2 +
    (2 / 41) * hr3 +
    (2 / 41) * hr4 +
    (1 / 41) * hr5 +
    (2 / 41) * hr6 +
    (2 / 41) * hr7 +
    (2 / 41) * hr8 +
    (2 / 41) * hr9 +
    (14 / 41) * hr10 +
    (11 / 41) * hr11 +
    (16 / 41) * hr12 +
    (14 / 41) * hr13 +
    (16 / 41) * hr14 +
    (11 / 41) * hr15 +
    (14 / 41) * hr16 +
    (2 / 41) * hr17 +
    (12 / 41) * hr18 +
    (4 / 41) * hr19 +
    (7 / 41) * hr20 +
    (16 / 41) * hr21 +
    (4 / 41) * hr22 +
    (8 / 41) * hr23 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell084 : Range (449 / 32000) (9 / 640) := by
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
  have hc1 : max 0 ((t 26) - a) ≤ rectangleMix θ η (31 / 96000) 0 (1539 / 224000) (27 / 4480) := by
    have he : (t 26) - a = 0 + 1 * s + (-27) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-27)
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : P (t 26) - P (t 27) ≤ max 0 ((t 26) - a) := by
    have h := windowPrefix_le_site (t := (t 26)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 26) - a)
    have hw : windowMass P a (t 26) ≤ max 0 ((t 26) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc2 : windowLev s (t 22) ≤ rectangleMix θ η (1783 / 384000) (7 / 1536) (56151 / 10192000) (13 / 2400) := by
    have he : t 22 = 0 + 1 * s + (-22) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-22)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3383, 47999⟩) (B := ⟨1783, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨67, 959⟩) (B := ⟨7, 1535⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨8627, 111999⟩) (B := ⟨56151, 10191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨171, 2239⟩) (B := ⟨13, 2399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 22) ≤ windowLev s (t 22) := by
    exact profile_le_windowLev (t := t 22) hP h420 hs₁ hs₂ ha.le hex
  have hr3 : (P (t 5) - P (t 9)) + (P (t 13) - P (t 17)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      4 5 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hr4 : (P (t 9) - P (t 13)) + (P (t 9) - P (t 13)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      4 9 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hr5 : (P (t 0) - P (t 5)) + (P (t 17) - P (t 22)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (87 / 200)) (lo := (1 / 100)) (τ := τ)
      5 0 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus26 : P (t 27) ≤ P (t 26) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 26 ≤ 27))
  have hcost : 1 * (max 0 (s - τ)) +
      (97892 / 420147) * (max 0 ((t 26) - a)) +
      1 * (windowLev s (t 22)) +
      (11 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (97892 / 420147) * (max 0 ((t 26) - a)) +
        1 * (windowLev s (t 22)) +
        (11 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (97892 / 420147) * (rectangleMix θ η (31 / 96000) 0 (1539 / 224000) (27 / 4480)) +
        1 * (rectangleMix θ η (1783 / 384000) (7 / 1536) (56151 / 10192000) (13 / 2400)) +
        (11 / 2) * a := by
          linarith only [hc0, hc1, hc2]
      _ = rectangleMix θ η (13211896907 / 161336448000) (629 / 7680) (4531 / 53760) (58673921 / 697132800) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (97892 / 420147) * hr1 +
    1 * hr2 +
    1 * hr3 +
    (1 / 2) * hr4 +
    1 * hr5 +
    (97892 / 420147) * hsurplus26 + hcost

theorem windowBatch16 : Range (107 / 8000) (9 / 640) :=
  (Range.join
    (Range.join
      windowCell080
      windowCell081)
    (Range.join
      windowCell082
      (Range.join
        windowCell083
        windowCell084)))

end Erdos361.Row22
