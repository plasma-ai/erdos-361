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
theorem windowCell100 : Range (1 / 50) (41 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (27 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1 / 1400) 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-27 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-27 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 15) ≤ rectangleMix θ η (1 / 150) (4411 / 728000) (1 / 150) (4411 / 728000) := by
    have he : t 15 = (1 / 4) + 0 * s + (-33 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-33 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨17, 199⟩) (B := ⟨1, 149⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨647, 7999⟩) (B := ⟨4411, 727999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨17, 199⟩) (B := ⟨1, 149⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨647, 7999⟩) (B := ⟨4411, 727999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 15) ≤ windowLev s (t 15) := by
    exact profile_le_windowLev (t := t 15) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 3)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 0 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 3) - P (t 6)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 3 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 6) - P (t 9)) + (P (t 6) - P (t 9)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 6 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (332 / 65) * (max 0 (s - τ)) +
      1 * (windowLev s (t 15)) +
      (15 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (332 / 65) * (max 0 (s - τ)) +
        1 * (windowLev s (t 15)) +
        (15 / 4) * a ≤
        (332 / 65) * (rectangleMix θ η 0 0 (1 / 1400) 0) +
        1 * (rectangleMix θ η (1 / 150) (4411 / 728000) (1 / 150) (4411 / 728000)) +
        (15 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (49 / 600) (7547 / 91000) (23291 / 273000) (7547 / 91000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (332 / 65) * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    (1 / 2) * hr4 +
    (267 / 65) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell101 : Range (41 / 2000) (21 / 1000) := by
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
  have hc1 : windowLev s (t 15) ≤ rectangleMix θ η (151 / 31500) (77 / 19200) (1447 / 254800) (157 / 33600) := by
    have he : t 15 = 0 + 1 * s + (-15) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-15)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨43, 599⟩) (B := ⟨151, 31499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨77, 1199⟩) (B := ⟨77, 19199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨219, 2799⟩) (B := ⟨1447, 254799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨99, 1399⟩) (B := ⟨157, 33599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 15) ≤ windowLev s (t 15) := by
    exact profile_le_windowLev (t := t 15) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 13) - P (t 15)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 5) - P (t 7)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 5 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 2) - P (t 5)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 2 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 5) - P (t 8)) + (P (t 7) - P (t 10)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 5 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 15)) +
      (15 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 15)) +
        (15 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (151 / 31500) (77 / 19200) (1447 / 254800) (157 / 33600)) +
        (15 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (41161 / 504000) (1589 / 19200) (84139 / 1019200) (2803 / 33600) := by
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
    1 * hr4 +
    (1 / 2) * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell102 : Range (21 / 1000) (43 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (25 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1 / 224) (3 / 2240) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-25 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-25 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 14) ≤ rectangleMix θ η (547 / 78000) (77 / 12000) (547 / 78000) (77 / 12000) := by
    have he : t 14 = (1 / 4) + 0 * s + (-31 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-31 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨349, 3999⟩) (B := ⟨547, 77999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨667, 7999⟩) (B := ⟨77, 11999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨349, 3999⟩) (B := ⟨547, 77999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨667, 7999⟩) (B := ⟨77, 11999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 14) ≤ windowLev s (t 14) := by
    exact profile_le_windowLev (t := t 14) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 3) - P (t 5)) + (P (t 9) - P (t 11)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 3 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 0) - P (t 3)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 3) - P (t 6)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 3 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 5) - P (t 8)) + (P (t 6) - P (t 9)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 5 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 14)) +
      (7 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 14)) +
        (7 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 (1 / 224) (3 / 2240)) +
        1 * (rectangleMix θ η (547 / 78000) (77 / 12000) (547 / 78000) (77 / 12000)) +
        (7 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (157 / 1950) (49 / 600) (18559 / 218400) (2789 / 33600) := by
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
    (1 / 2) * hr4 +
    (1 / 2) * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell103 : Range (43 / 2000) (11 / 500) := by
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
  have hc1 : windowLev s (t 14) ≤ rectangleMix θ η (3097 / 546000) (227 / 48000) (226 / 34125) (893 / 159250) := by
    have he : t 14 = 0 + 1 * s + (-14) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-14)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨469, 5999⟩) (B := ⟨3097, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨427, 5999⟩) (B := ⟨227, 47999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨593, 6999⟩) (B := ⟨226, 34124⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨68, 874⟩) (B := ⟨893, 159249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 14) ≤ windowLev s (t 14) := by
    exact profile_le_windowLev (t := t 14) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 12) - P (t 14)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 2) - P (t 4)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 4) - P (t 6)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr5 : (P (t 6) - P (t 8)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 6 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 14)) +
      (7 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 14)) +
        (7 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (3097 / 546000) (227 / 48000) (226 / 34125) (893 / 159250)) +
        (7 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (88367 / 1092000) (3923 / 48000) (17881 / 218400) (52621 / 637000) := by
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
    (1 / 2) * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell104 : Range (11 / 500) (9 / 400) := by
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
  have hc1 : windowLev s (t 14) ≤ rectangleMix θ η (227 / 48000) (77 / 19200) (893 / 159250) (157 / 33600) := by
    have he : t 14 = 0 + 1 * s + (-14) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-14)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨427, 5999⟩) (B := ⟨227, 47999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨77, 1199⟩) (B := ⟨77, 19199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨68, 874⟩) (B := ⟨893, 159249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨99, 1399⟩) (B := ⟨157, 33599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 14) ≤ windowLev s (t 14) := by
    exact profile_le_windowLev (t := t 14) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 6) - P (t 8)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 6 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 0) - P (t 3)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 3) - P (t 6)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 3 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 14)) +
      (7 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 14)) +
        (7 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (227 / 48000) (77 / 19200) (893 / 159250) (157 / 33600)) +
        (7 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (3923 / 48000) (1589 / 19200) (52621 / 637000) (2803 / 33600) := by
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

theorem windowBatch20 : Range (1 / 50) (9 / 400) :=
  (Range.join
    (Range.join
      windowCell100
      windowCell101)
    (Range.join
      windowCell102
      (Range.join
        windowCell103
        windowCell104)))

end Erdos361.Row22
