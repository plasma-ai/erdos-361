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
theorem windowCell000 : Range (1 / 285) (3257 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (151 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (13 / 3990) (22951 / 25536000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-151 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-151 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr2 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr3 : P (t 42) - P (t 43) ≤ P (t 41) - P (t 42) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 41
  have hr4 : P (t 44) - P (t 45) ≤ P (t 43) - P (t 44) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 43
  have hr5 : P (t 45) - P (t 46) ≤ P (t 44) - P (t 45) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 44
  have hr6 : P (t 65) - P (t 66) ≤ P (t 64) - P (t 65) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 64
  have hr7 : P (t 66) - P (t 67) ≤ P (t 65) - P (t 66) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 65
  have hc8 : windowLev s (t 87) ≤ rectangleMix θ η (41 / 7410) (980597 / 191520000) (41 / 7410) (980597 / 191520000) := by
    have he : t 87 = (1 / 4) + 0 * s + (-197 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-197 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨22, 284⟩) (B := ⟨41, 7409⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨270371, 3647999⟩) (B := ⟨980597, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨22, 284⟩) (B := ⟨41, 7409⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨270371, 3647999⟩) (B := ⟨980597, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 87) ≤ windowLev s (t 87) := by
    exact profile_le_windowLev (t := t 87) hP h420 hs₁ hs₂ ha.le hex
  have hc9 : windowLev s (t 88) ≤ rectangleMix θ η (101 / 19950) (135743 / 29184000) (101 / 19950) (135743 / 29184000) := by
    have he : t 88 = (1 / 4) + 0 * s + (-201 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-201 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨7, 94⟩) (B := ⟨101, 19949⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨85781, 1215999⟩) (B := ⟨135743, 29183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨7, 94⟩) (B := ⟨101, 19949⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨85781, 1215999⟩) (B := ⟨135743, 29183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 88) ≤ windowLev s (t 88) := by
    exact profile_le_windowLev (t := t 88) hP h420 hs₁ hs₂ ha.le hex
  have hr10 : (P (t 0) - P (t 21)) + (P (t 67) - P (t 88)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 0 67 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 21) - P (t 42)) + (P (t 46) - P (t 67)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 21 46 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 24) - P (t 45)) + (P (t 43) - P (t 64)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 24 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 0) - P (t 23)) + (P (t 64) - P (t 87)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 0 64 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 21) - P (t 44)) + (P (t 43) - P (t 66)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 21 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 23) - P (t 46)) + (P (t 41) - P (t 64)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 23 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (4 / 9) * (windowLev s (t 87)) +
      (5 / 9) * (windowLev s (t 88)) +
      (197 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (4 / 9) * (windowLev s (t 87)) +
        (5 / 9) * (windowLev s (t 88)) +
        (197 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (13 / 3990) (22951 / 25536000)) +
        (4 / 9) * (rectangleMix θ η (41 / 7410) (980597 / 191520000) (41 / 7410) (980597 / 191520000)) +
        (5 / 9) * (rectangleMix θ η (101 / 19950) (135743 / 29184000) (101 / 19950) (135743 / 29184000)) +
        (197 / 9) * a := by
          linarith only [hc0, hc8, hc9]
      _ = rectangleMix θ η (7663 / 93366) (2289896723 / 27578880000) (19918 / 233415) (2314683803 / 27578880000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 12) * hr1 +
    (1 / 6) * hr2 +
    (7 / 36) * hr3 +
    (2 / 9) * hr4 +
    (7 / 36) * hr5 +
    (1 / 12) * hr6 +
    (1 / 6) * hr7 +
    (4 / 9) * hr8 +
    (5 / 9) * hr9 +
    (5 / 9) * hr10 +
    (7 / 18) * hr11 +
    (1 / 6) * hr12 +
    (4 / 9) * hr13 +
    (1 / 4) * hr14 +
    (7 / 36) * hr15 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell001 : Range (3257 / 912000) (1657 / 456000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (149 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (68549 / 25536000) (4549 / 12768000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-149 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-149 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr2 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr3 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr4 : P (t 43) - P (t 44) ≤ P (t 42) - P (t 43) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 42
  have hr5 : P (t 64) - P (t 65) ≤ P (t 63) - P (t 64) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 63
  have hr6 : P (t 65) - P (t 66) ≤ P (t 64) - P (t 65) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 64
  have hr7 : P (t 66) - P (t 67) ≤ P (t 65) - P (t 66) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 65
  have hc8 : windowLev s (t 86) ≤ rectangleMix θ η (68413 / 12768000) (31613 / 6384000) (68413 / 12768000) (31613 / 6384000) := by
    have he : t 86 = (1 / 4) + 0 * s + (-195 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-195 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨18459, 243199⟩) (B := ⟨68413, 12767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨8859, 121599⟩) (B := ⟨31613, 6383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨18459, 243199⟩) (B := ⟨68413, 12767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨8859, 121599⟩) (B := ⟨31613, 6383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 86) ≤ windowLev s (t 86) := by
    exact profile_le_windowLev (t := t 86) hP h420 hs₁ hs₂ ha.le hex
  have hc9 : windowLev s (t 87) ≤ rectangleMix θ η (934999 / 191520000) (21819 / 4864000) (934999 / 191520000) (21819 / 4864000) := by
    have he : t 87 = (1 / 4) + 0 * s + (-199 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-199 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨263857, 3647999⟩) (B := ⟨934999, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨126257, 1823999⟩) (B := ⟨21819, 4863999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨263857, 3647999⟩) (B := ⟨934999, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨126257, 1823999⟩) (B := ⟨21819, 4863999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 87) ≤ windowLev s (t 87) := by
    exact profile_le_windowLev (t := t 87) hP h420 hs₁ hs₂ ha.le hex
  have hr10 : (P (t 0) - P (t 20)) + (P (t 67) - P (t 87)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 67 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr11 : (P (t 23) - P (t 43)) + (P (t 44) - P (t 64)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 23 44 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr12 : (P (t 24) - P (t 44)) + (P (t 43) - P (t 63)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 24 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr13 : (P (t 0) - P (t 23)) + (P (t 63) - P (t 86)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 0 63 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 19) - P (t 42)) + (P (t 44) - P (t 67)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 19 44 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 21) - P (t 44)) + (P (t 42) - P (t 65)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 21 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (7 / 13) * (windowLev s (t 86)) +
      (6 / 13) * (windowLev s (t 87)) +
      (281 / 13) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (7 / 13) * (windowLev s (t 86)) +
        (6 / 13) * (windowLev s (t 87)) +
        (281 / 13) * a ≤
        1 * (rectangleMix θ η 0 0 (68549 / 25536000) (4549 / 12768000)) +
        (7 / 13) * (rectangleMix θ η (68413 / 12768000) (31613 / 6384000) (68413 / 12768000) (31613 / 6384000)) +
        (6 / 13) * (rectangleMix θ η (934999 / 191520000) (21819 / 4864000) (934999 / 191520000) (21819 / 4864000)) +
        (281 / 13) * a := by
          linarith only [hc0, hc8, hc9]
      _ = rectangleMix θ η (3596297 / 43680000) (2633049 / 31616000) (141114971 / 1659840000) (55530577 / 663936000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (3 / 13) * hr1 +
    (1 / 13) * hr2 +
    (2 / 13) * hr3 +
    (1 / 13) * hr4 +
    (5 / 13) * hr5 +
    (6 / 13) * hr6 +
    (3 / 13) * hr7 +
    (7 / 13) * hr8 +
    (6 / 13) * hr9 +
    (6 / 13) * hr10 +
    (4 / 13) * hr11 +
    (2 / 13) * hr12 +
    (7 / 13) * hr13 +
    (3 / 13) * hr14 +
    (4 / 13) * hr15 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell002 : Range (1657 / 456000) (1337 / 364800) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (147 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (9249 / 4256000) (3489 / 3404800) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-147 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-147 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr2 : P (t 40) - P (t 41) ≤ P (t 39) - P (t 40) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 39
  have hr3 : P (t 41) - P (t 42) ≤ P (t 40) - P (t 41) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 40
  have hr4 : P (t 43) - P (t 44) ≤ P (t 42) - P (t 43) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 42
  have hr5 : P (t 44) - P (t 45) ≤ P (t 43) - P (t 44) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 43
  have hr6 : P (t 45) - P (t 46) ≤ P (t 44) - P (t 45) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 44
  have hr7 : P (t 63) - P (t 64) ≤ P (t 62) - P (t 63) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 62
  have hr8 : P (t 64) - P (t 65) ≤ P (t 63) - P (t 64) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 63
  have hr9 : P (t 65) - P (t 66) ≤ P (t 64) - P (t 65) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 64
  have hc10 : windowLev s (t 85) ≤ rectangleMix θ η (497393 / 95760000) (382513 / 76608000) (497393 / 95760000) (382513 / 76608000) := by
    have he : t 85 = (1 / 4) + 0 * s + (-193 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-193 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨136199, 1823999⟩) (B := ⟨497393, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨106759, 1459199⟩) (B := ⟨382513, 76607999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨136199, 1823999⟩) (B := ⟨497393, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨106759, 1459199⟩) (B := ⟨382513, 76607999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr10 : P (t 85) ≤ windowLev s (t 85) := by
    exact profile_le_windowLev (t := t 85) hP h420 hs₁ hs₂ ha.le hex
  have hc11 : windowLev s (t 86) ≤ rectangleMix θ η (68771 / 14592000) (52771 / 11673600) (68771 / 14592000) (52771 / 11673600) := by
    have he : t 86 = (1 / 4) + 0 * s + (-197 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-197 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨129571, 1823999⟩) (B := ⟨68771, 14591999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨101411, 1459199⟩) (B := ⟨52771, 11673599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨129571, 1823999⟩) (B := ⟨68771, 14591999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨101411, 1459199⟩) (B := ⟨52771, 11673599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr11 : P (t 86) ≤ windowLev s (t 86) := by
    exact profile_le_windowLev (t := t 86) hP h420 hs₁ hs₂ ha.le hex
  have hr12 : (P (t 0) - P (t 20)) + (P (t 66) - P (t 86)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 66 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr13 : (P (t 20) - P (t 40)) + (P (t 46) - P (t 66)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 20 46 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr14 : (P (t 24) - P (t 44)) + (P (t 42) - P (t 62)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 24 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr15 : (P (t 0) - P (t 23)) + (P (t 62) - P (t 85)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 0 62 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 20) - P (t 43)) + (P (t 42) - P (t 65)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 20 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 22) - P (t 45)) + (P (t 40) - P (t 63)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 22 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 23) - P (t 46)) + (P (t 39) - P (t 62)) ≤ (23 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      23 23 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (6 / 13) * (windowLev s (t 85)) +
      (7 / 13) * (windowLev s (t 86)) +
      (278 / 13) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (6 / 13) * (windowLev s (t 85)) +
        (7 / 13) * (windowLev s (t 86)) +
        (278 / 13) * a ≤
        1 * (rectangleMix θ η 0 0 (9249 / 4256000) (3489 / 3404800)) +
        (6 / 13) * (rectangleMix θ η (497393 / 95760000) (382513 / 76608000) (497393 / 95760000) (382513 / 76608000)) +
        (7 / 13) * (rectangleMix θ η (68771 / 14592000) (52771 / 11673600) (68771 / 14592000) (52771 / 11673600)) +
        (278 / 13) * a := by
          linarith only [hc0, hc10, hc11]
      _ = rectangleMix θ η (548688991 / 6639360000) (441457631 / 5311488000) (563117431 / 6639360000) (446900471 / 5311488000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (2 / 13) * hr1 +
    (2 / 13) * hr2 +
    (1 / 13) * hr3 +
    (3 / 13) * hr4 +
    (4 / 13) * hr5 +
    (3 / 13) * hr6 +
    (2 / 13) * hr7 +
    (2 / 13) * hr8 +
    (2 / 13) * hr9 +
    (6 / 13) * hr10 +
    (7 / 13) * hr11 +
    (7 / 13) * hr12 +
    (5 / 13) * hr13 +
    (2 / 13) * hr14 +
    (6 / 13) * hr15 +
    (2 / 13) * hr16 +
    (2 / 13) * hr17 +
    (2 / 13) * hr18 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell003 : Range (1337 / 364800) (3371 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (145 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (5837 / 2042880) (8807 / 5107200) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-145 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-145 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 84) - P (t 85) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 84)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc3 : windowLev s (t 84) ≤ rectangleMix θ η (401231 / 76608000) (964973 / 191520000) (401231 / 76608000) (964973 / 191520000) := by
    have he : t 84 = (1 / 4) + 0 * s + (-191 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-191 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨109433, 1459199⟩) (B := ⟨401231, 76607999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨268139, 3647999⟩) (B := ⟨964973, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨109433, 1459199⟩) (B := ⟨401231, 76607999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨268139, 3647999⟩) (B := ⟨964973, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 84) ≤ windowLev s (t 84) := by
    exact profile_le_windowLev (t := t 84) hP h420 hs₁ hs₂ ha.le hex
  have hc4 : windowLev s (t 85) ≤ rectangleMix θ η (11089 / 2334720) (26611 / 5836800) (11089 / 2334720) (26611 / 5836800) := by
    have he : t 85 = (1 / 4) + 0 * s + (-195 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-195 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨6939, 97279⟩) (B := ⟨11089, 2334719⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨16977, 243199⟩) (B := ⟨26611, 5836799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨6939, 97279⟩) (B := ⟨11089, 2334719⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨16977, 243199⟩) (B := ⟨26611, 5836799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr4 : P (t 85) ≤ windowLev s (t 85) := by
    exact profile_le_windowLev (t := t 85) hP h420 hs₁ hs₂ ha.le hex
  have hr5 : (P (t 84) - P (t 85)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 84)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 84) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 0) - P (t 21)) + (P (t 63) - P (t 84)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 0 63 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 21) - P (t 42)) + (P (t 42) - P (t 63)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 21 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (267421047 / 269195080) * (max 0 (s - τ)) +
      (497280537 / 500579425) * (windowLev s (t 84)) +
      (3298888 / 500579425) * (windowLev s (t 85)) +
      (43119108292083714703 / 2052943968842641225) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (267421047 / 269195080) * (max 0 (s - τ)) +
        (497280537 / 500579425) * (windowLev s (t 84)) +
        (3298888 / 500579425) * (windowLev s (t 85)) +
        (43119108292083714703 / 2052943968842641225) * a ≤
        (267421047 / 269195080) * (rectangleMix θ η 0 0 (5837 / 2042880) (8807 / 5107200)) +
        (497280537 / 500579425) * (rectangleMix θ η (401231 / 76608000) (964973 / 191520000) (401231 / 76608000) (964973 / 191520000)) +
        (3298888 / 500579425) * (rectangleMix θ η (11089 / 2334720) (26611 / 5836800) (11089 / 2334720) (26611 / 5836800)) +
        (43119108292083714703 / 2052943968842641225) * a := by
          linarith only [hc0, hc3, hc4]
      _ = rectangleMix θ η (151225159858717599511413 / 1839437796083006537600000) (380166566995619388118879 / 4598594490207516344000000) (160035321363671418253927398519677 / 1881636897752036799813069030400000) (396946495026510801160423582441591 / 4704092244380091999532672576000000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (267421047 / 269195080) * hr0 +
    (2079004 / 315471949) * hr1 +
    (12 / 157918766834049325) * hr2 +
    (497280537 / 500579425) * hr3 +
    (3298888 / 500579425) * hr4 +
    (2079004 / 315471949) * hr5 +
    1 * hr6 +
    1 * hr7 +
    (3 / 84923496548810920) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell004 : Range (3371 / 912000) (857 / 228000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (143 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (91229 / 25536000) (8543 / 6384000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-143 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-143 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr3 : P (t 42) - P (t 43) ≤ P (t 41) - P (t 42) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 41
  have hr4 : P (t 63) - P (t 64) ≤ P (t 62) - P (t 63) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 62
  have hr5 : P (t 83) - P (t 84) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 83)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc6 : windowLev s (t 83) ≤ rectangleMix θ η (112463 / 21280000) (26021 / 5320000) (112463 / 21280000) (26021 / 5320000) := by
    have he : t 83 = (1 / 4) + 0 * s + (-189 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-189 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨91627, 1215999⟩) (B := ⟨112463, 21279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨22009, 303999⟩) (B := ⟨26021, 5319999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨91627, 1215999⟩) (B := ⟨112463, 21279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨22009, 303999⟩) (B := ⟨26021, 5319999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 83) ≤ windowLev s (t 83) := by
    exact profile_le_windowLev (t := t 83) hP h420 hs₁ hs₂ ha.le hex
  have hc7 : windowLev s (t 84) ≤ rectangleMix θ η (917779 / 191520000) (10733 / 2432000) (917779 / 191520000) (10733 / 2432000) := by
    have he : t 84 = (1 / 4) + 0 * s + (-193 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-193 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨261397, 3647999⟩) (B := ⟨917779, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨62599, 911999⟩) (B := ⟨10733, 2431999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨261397, 3647999⟩) (B := ⟨917779, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨62599, 911999⟩) (B := ⟨10733, 2431999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 84) ≤ windowLev s (t 84) := by
    exact profile_le_windowLev (t := t 84) hP h420 hs₁ hs₂ ha.le hex
  have hr8 : (P (t 83) - P (t 84)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 83)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 83) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 22) - P (t 41)) + (P (t 43) - P (t 62)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 22 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr10 : (P (t 0) - P (t 20)) + (P (t 64) - P (t 84)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 64 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hr11 : (P (t 0) - P (t 21)) + (P (t 62) - P (t 83)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 0 62 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 20) - P (t 41)) + (P (t 42) - P (t 63)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 20 42 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 21) - P (t 42)) + (P (t 41) - P (t 62)) ≤ (21 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      21 21 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (853704493 / 926391963) * (max 0 (s - τ)) +
      (439506565 / 564425222) * (windowLev s (t 83)) +
      (124918657 / 564425222) * (windowLev s (t 84)) +
      (40450445462511820969 / 1942121960536794348) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (853704493 / 926391963) * (max 0 (s - τ)) +
        (439506565 / 564425222) * (windowLev s (t 83)) +
        (124918657 / 564425222) * (windowLev s (t 84)) +
        (40450445462511820969 / 1942121960536794348) * a ≤
        (853704493 / 926391963) * (rectangleMix θ η 0 0 (91229 / 25536000) (8543 / 6384000)) +
        (439506565 / 564425222) * (rectangleMix θ η (112463 / 21280000) (26021 / 5320000) (112463 / 21280000) (26021 / 5320000)) +
        (124918657 / 564425222) * (rectangleMix θ η (917779 / 191520000) (10733 / 2432000) (917779 / 191520000) (10733 / 2432000)) +
        (40450445462511820969 / 1942121960536794348) * a := by
          linarith only [hc0, hc6, hc7]
      _ = rectangleMix θ η (5093409291539326459965227 / 61992532980334475588160000) (4119922361489373082519481 / 49594026384267580470528000) (515035132583855641619527 / 6027051817532518459960000) (29267568849743583121078879 / 347158184689873063293696000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (853704493 / 926391963) * hr0 +
    (72687470 / 926391963) * hr1 +
    (1 / 7) * hr2 +
    (1 / 7) * hr3 +
    (1 / 7) * hr4 +
    (953 / 522878989375290786) * hr5 +
    (439506565 / 564425222) * hr6 +
    (124918657 / 564425222) * hr7 +
    (72687470 / 926391963) * hr8 +
    (1 / 7) * hr9 +
    (1 / 7) * hr10 +
    (6 / 7) * hr11 +
    (2 / 7) * hr12 +
    (4 / 7) * hr13 + hcost

theorem windowBatch00 : Range (1 / 285) (857 / 228000) :=
  (Range.join
    (Range.join
      windowCell000
      windowCell001)
    (Range.join
      windowCell002
      (Range.join
        windowCell003
        windowCell004)))

end Erdos361.Row22
