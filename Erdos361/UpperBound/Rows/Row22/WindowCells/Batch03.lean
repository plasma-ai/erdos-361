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
theorem windowCell015 : Range (3941 / 912000) (1999 / 456000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (123 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (24133 / 8512000) (3887 / 4256000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-123 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-123 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr2 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr3 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr4 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr5 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr6 : P (t 38) - P (t 39) ≤ P (t 37) - P (t 38) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 37
  have hr7 : P (t 39) - P (t 40) ≤ P (t 38) - P (t 39) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 38
  have hr8 : P (t 53) - P (t 54) ≤ P (t 52) - P (t 53) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 52
  have hr9 : P (t 54) - P (t 55) ≤ P (t 53) - P (t 54) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 53
  have hc10 : windowLev s (t 71) ≤ rectangleMix θ η (1030493 / 191520000) (483127 / 95760000) (1030493 / 191520000) (483127 / 95760000) := by
    have he : t 71 = (1 / 4) + 0 * s + (-161 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-161 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨277499, 3647999⟩) (B := ⟨1030493, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨134161, 1823999⟩) (B := ⟨483127, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨277499, 3647999⟩) (B := ⟨1030493, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨134161, 1823999⟩) (B := ⟨483127, 95759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr10 : P (t 71) ≤ windowLev s (t 71) := by
    exact profile_le_windowLev (t := t 71) hP h420 hs₁ hs₂ ha.le hex
  have hc11 : windowLev s (t 72) ≤ rectangleMix θ η (61343 / 12768000) (13073 / 2918400) (61343 / 12768000) (13073 / 2918400) := by
    have he : t 72 = (1 / 4) + 0 * s + (-165 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-165 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨17449, 243199⟩) (B := ⟨61343, 12767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨8411, 121599⟩) (B := ⟨13073, 2918399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨17449, 243199⟩) (B := ⟨61343, 12767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨8411, 121599⟩) (B := ⟨13073, 2918399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr11 : P (t 72) ≤ windowLev s (t 72) := by
    exact profile_le_windowLev (t := t 72) hP h420 hs₁ hs₂ ha.le hex
  have hr12 : (P (t 18) - P (t 33)) + (P (t 40) - P (t 55)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      15 18 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 0) - P (t 17)) + (P (t 55) - P (t 72)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 55 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 18) - P (t 35)) + (P (t 37) - P (t 54)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 18 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 20) - P (t 37)) + (P (t 35) - P (t 52)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 20 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 0) - P (t 19)) + (P (t 52) - P (t 71)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 52 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 16) - P (t 35)) + (P (t 36) - P (t 55)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 16 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 19) - P (t 38)) + (P (t 33) - P (t 52)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (4 / 9) * (windowLev s (t 71)) +
      (5 / 9) * (windowLev s (t 72)) +
      (161 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (4 / 9) * (windowLev s (t 71)) +
        (5 / 9) * (windowLev s (t 72)) +
        (161 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (24133 / 8512000) (3887 / 4256000)) +
        (4 / 9) * (rectangleMix θ η (1030493 / 191520000) (483127 / 95760000) (1030493 / 191520000) (483127 / 95760000)) +
        (5 / 9) * (rectangleMix θ η (61343 / 12768000) (13073 / 2918400) (61343 / 12768000) (13073 / 2918400)) +
        (161 / 9) * a := by
          linarith only [hc0, hc10, hc11]
      _ = rectangleMix θ η (141967907 / 1723680000) (1146615793 / 13789440000) (293709679 / 3447360000) (1159209673 / 13789440000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (5 / 18) * hr1 +
    (7 / 72) * hr2 +
    (1 / 6) * hr3 +
    (1 / 3) * hr4 +
    (1 / 36) * hr5 +
    (1 / 6) * hr6 +
    (1 / 12) * hr7 +
    (7 / 72) * hr8 +
    (7 / 36) * hr9 +
    (4 / 9) * hr10 +
    (5 / 9) * hr11 +
    (1 / 12) * hr12 +
    (5 / 9) * hr13 +
    (7 / 24) * hr14 +
    (7 / 72) * hr15 +
    (4 / 9) * hr16 +
    (5 / 18) * hr17 +
    (1 / 4) * hr18 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell016 : Range (1999 / 456000) (811 / 182400) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (121 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (39647 / 12768000) (6203 / 5107200) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-121 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-121 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr2 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr3 : P (t 53) - P (t 54) ≤ P (t 52) - P (t 53) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 52
  have hr4 : P (t 54) - P (t 55) ≤ P (t 53) - P (t 54) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 53
  have hc5 : windowLev s (t 70) ≤ rectangleMix θ η (170371 / 31920000) (63919 / 12768000) (170371 / 31920000) (63919 / 12768000) := by
    have he : t 70 = (1 / 4) + 0 * s + (-159 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-159 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨46053, 607999⟩) (B := ⟨170371, 31919999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨17817, 243199⟩) (B := ⟨63919, 12767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨46053, 607999⟩) (B := ⟨170371, 31919999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨17817, 243199⟩) (B := ⟨63919, 12767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr5 : P (t 70) ≤ windowLev s (t 70) := by
    exact profile_le_windowLev (t := t 70) hP h420 hs₁ hs₂ ha.le hex
  have hc6 : windowLev s (t 71) ≤ rectangleMix θ η (23121 / 4864000) (8629 / 1945600) (23121 / 4864000) (8629 / 1945600) := by
    have he : t 71 = (1 / 4) + 0 * s + (-163 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-163 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨130163, 1823999⟩) (B := ⟨23121, 4863999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨50207, 729599⟩) (B := ⟨8629, 1945599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨130163, 1823999⟩) (B := ⟨23121, 4863999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨50207, 729599⟩) (B := ⟨8629, 1945599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 71) ≤ windowLev s (t 71) := by
    exact profile_le_windowLev (t := t 71) hP h420 hs₁ hs₂ ha.le hex
  have hr7 : (P (t 0) - P (t 16)) + (P (t 55) - P (t 71)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 0 55 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr8 : (P (t 18) - P (t 34)) + (P (t 37) - P (t 53)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 18 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr9 : (P (t 0) - P (t 18)) + (P (t 52) - P (t 70)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 0 52 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr10 : (P (t 16) - P (t 34)) + (P (t 36) - P (t 54)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 16 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr11 : (P (t 18) - P (t 36)) + (P (t 34) - P (t 52)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 18 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (7 / 9) * (windowLev s (t 70)) +
      (2 / 9) * (windowLev s (t 71)) +
      (158 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (7 / 9) * (windowLev s (t 70)) +
        (2 / 9) * (windowLev s (t 71)) +
        (158 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (39647 / 12768000) (6203 / 5107200)) +
        (7 / 9) * (rectangleMix θ η (170371 / 31920000) (63919 / 12768000) (170371 / 31920000) (63919 / 12768000)) +
        (2 / 9) * (rectangleMix θ η (23121 / 4864000) (8629 / 1945600) (23121 / 4864000) (8629 / 1945600)) +
        (158 / 9) * a := by
          linarith only [hc0, hc5, hc6]
      _ = rectangleMix θ η (8992381 / 109440000) (403401 / 4864000) (65325487 / 766080000) (8595481 / 102144000) := by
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
theorem windowCell017 : Range (811 / 182400) (257 / 57000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (119 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (17557 / 5107200) (2519 / 1596000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-119 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-119 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 69) - P (t 70) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 69)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc3 : windowLev s (t 69) ≤ rectangleMix θ η (203111 / 38304000) (59557 / 11970000) (203111 / 38304000) (59557 / 11970000) := by
    have he : t 69 = (1 / 4) + 0 * s + (-157 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-157 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨55073, 729599⟩) (B := ⟨203111, 38303999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨16651, 227999⟩) (B := ⟨59557, 11969999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨55073, 729599⟩) (B := ⟨203111, 38303999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨16651, 227999⟩) (B := ⟨59557, 11969999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 69) ≤ windowLev s (t 69) := by
    exact profile_le_windowLev (t := t 69) hP h420 hs₁ hs₂ ha.le hex
  have hc4 : windowLev s (t 70) ≤ rectangleMix θ η (27509 / 5836800) (8023 / 1824000) (27509 / 5836800) (8023 / 1824000) := by
    have he : t 70 = (1 / 4) + 0 * s + (-161 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-161 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨51829, 729599⟩) (B := ⟨27509, 5836799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨15623, 227999⟩) (B := ⟨8023, 1823999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨51829, 729599⟩) (B := ⟨27509, 5836799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨15623, 227999⟩) (B := ⟨8023, 1823999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr4 : P (t 70) ≤ windowLev s (t 70) := by
    exact profile_le_windowLev (t := t 70) hP h420 hs₁ hs₂ ha.le hex
  have hr5 : (P (t 69) - P (t 70)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 69)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 69) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 0) - P (t 17)) + (P (t 52) - P (t 69)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 52 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 17) - P (t 34)) + (P (t 35) - P (t 52)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 17 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 17) - P (t 35)) + (P (t 34) - P (t 52)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 17 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hcost : (742639789 / 814070381) * (max 0 (s - τ)) +
      (905540391 / 992639530) * (windowLev s (t 69)) +
      (87099139 / 992639530) * (windowLev s (t 70)) +
      (90853962030363826083 / 5252509862487946045) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (742639789 / 814070381) * (max 0 (s - τ)) +
        (905540391 / 992639530) * (windowLev s (t 69)) +
        (87099139 / 992639530) * (windowLev s (t 70)) +
        (90853962030363826083 / 5252509862487946045) * a ≤
        (742639789 / 814070381) * (rectangleMix θ η 0 0 (17557 / 5107200) (2519 / 1596000)) +
        (905540391 / 992639530) * (rectangleMix θ η (203111 / 38304000) (59557 / 11970000) (203111 / 38304000) (59557 / 11970000)) +
        (87099139 / 992639530) * (rectangleMix θ η (27509 / 5836800) (8023 / 1824000) (27509 / 5836800) (8023 / 1824000)) +
        (90853962030363826083 / 5252509862487946045) * a := by
          linarith only [hc0, hc3, hc4]
      _ = rectangleMix θ η (25188224964906041003591363 / 306578495653696434754560000) (7943663519958430236529681 / 95805779891780135860800000) (61015901480432404277979447 / 715349823191958347760640000) (18857084536477579232435789 / 223546819747486983675200000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (742639789 / 814070381) * hr0 +
    (71430592 / 814070381) * hr1 +
    (199 / 808078440382760930) * hr2 +
    (905540391 / 992639530) * hr3 +
    (87099139 / 992639530) * hr4 +
    (71430592 / 814070381) * hr5 +
    1 * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell018 : Range (257 / 57000) (521 / 114000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (117 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (2039 / 532000) (2167 / 1064000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-117 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-117 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 68) ≤ rectangleMix θ η (12631 / 2394000) (23743 / 4788000) (12631 / 2394000) (23743 / 4788000) := by
    have he : t 68 = (1 / 4) + 0 * s + (-155 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-155 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3433, 45599⟩) (B := ⟨12631, 2393999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨6649, 91199⟩) (B := ⟨23743, 4787999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨3433, 45599⟩) (B := ⟨12631, 2393999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨6649, 91199⟩) (B := ⟨23743, 4787999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 68) ≤ windowLev s (t 68) := by
    exact profile_le_windowLev (t := t 68) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 69) ≤ rectangleMix θ η (8537 / 1824000) (15961 / 3648000) (8537 / 1824000) (15961 / 3648000) := by
    have he : t 69 = (1 / 4) + 0 * s + (-159 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-159 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨5379, 75999⟩) (B := ⟨8537, 1823999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨10387, 151999⟩) (B := ⟨15961, 3647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨5379, 75999⟩) (B := ⟨8537, 1823999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨10387, 151999⟩) (B := ⟨15961, 3647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 69) ≤ windowLev s (t 69) := by
    exact profile_le_windowLev (t := t 69) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 68) - P (t 69)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 68)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 68) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 17)) + (P (t 51) - P (t 68)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 51 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 17) - P (t 34)) + (P (t 34) - P (t 51)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 17 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (623269075 / 766622453) * (max 0 (s - τ)) +
      (623269075 / 766622453) * (windowLev s (t 68)) +
      (143353378 / 766622453) * (windowLev s (t 69)) +
      (170427035759 / 9966091889) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (623269075 / 766622453) * (max 0 (s - τ)) +
        (623269075 / 766622453) * (windowLev s (t 68)) +
        (143353378 / 766622453) * (windowLev s (t 69)) +
        (170427035759 / 9966091889) * a ≤
        (623269075 / 766622453) * (rectangleMix θ η 0 0 (2039 / 532000) (2167 / 1064000)) +
        (623269075 / 766622453) * (rectangleMix θ η (12631 / 2394000) (23743 / 4788000) (12631 / 2394000) (23743 / 4788000)) +
        (143353378 / 766622453) * (rectangleMix θ η (8537 / 1824000) (15961 / 3648000) (8537 / 1824000) (15961 / 3648000)) +
        (170427035759 / 9966091889) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (15702506370299057 / 190870591858128000) (31685616683035121 / 381741183716256000) (16297262131655957 / 190870591858128000) (32317708755060821 / 381741183716256000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (623269075 / 766622453) * hr0 +
    (143353378 / 766622453) * hr1 +
    (623269075 / 766622453) * hr2 +
    (143353378 / 766622453) * hr3 +
    (143353378 / 766622453) * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell019 : Range (521 / 114000) (11 / 2375) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (115 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (2759 / 638400) (17 / 6650) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-115 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-115 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr3 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr4 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr5 : P (t 51) - P (t 52) ≤ P (t 50) - P (t 51) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 50
  have hr6 : P (t 52) - P (t 53) ≤ P (t 51) - P (t 52) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 51
  have hr7 : P (t 67) - P (t 68) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 67)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc8 : windowLev s (t 67) ≤ rectangleMix θ η (14001 / 2660000) (823 / 166250) (14001 / 2660000) (823 / 166250) := by
    have he : t 67 = (1 / 4) + 0 * s + (-153 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-153 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨11429, 151999⟩) (B := ⟨14001, 2659999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨173, 2374⟩) (B := ⟨823, 166249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨11429, 151999⟩) (B := ⟨14001, 2659999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨173, 2374⟩) (B := ⟨823, 166249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 67) ≤ windowLev s (t 67) := by
    exact profile_le_windowLev (t := t 67) hP h420 hs₁ hs₂ ha.le hex
  have hc9 : windowLev s (t 68) ≤ rectangleMix θ η (17003 / 3648000) (497 / 114000) (17003 / 3648000) (497 / 114000) := by
    have he : t 68 = (1 / 4) + 0 * s + (-157 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-157 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨32203, 455999⟩) (B := ⟨17003, 3647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨162, 2374⟩) (B := ⟨497, 113999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨32203, 455999⟩) (B := ⟨17003, 3647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨162, 2374⟩) (B := ⟨497, 113999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 68) ≤ windowLev s (t 68) := by
    exact profile_le_windowLev (t := t 68) hP h420 hs₁ hs₂ ha.le hex
  have hr10 : (P (t 67) - P (t 68)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 67)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 67) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 0) - P (t 15)) + (P (t 53) - P (t 68)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      15 0 53 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 18) - P (t 33)) + (P (t 35) - P (t 50)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      15 18 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 0) - P (t 17)) + (P (t 50) - P (t 67)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 50 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 14) - P (t 31)) + (P (t 36) - P (t 53)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 14 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 16) - P (t 33)) + (P (t 34) - P (t 51)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 16 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 17) - P (t 34)) + (P (t 33) - P (t 50)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 17 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 17) - P (t 36)) + (P (t 31) - P (t 50)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 17 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (138117638 / 191761097) * (max 0 (s - τ)) +
      (250490861 / 433824205) * (windowLev s (t 67)) +
      (183333344 / 433824205) * (windowLev s (t 68)) +
      (256427939101440323323 / 15140690192983425070) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (138117638 / 191761097) * (max 0 (s - τ)) +
        (250490861 / 433824205) * (windowLev s (t 67)) +
        (183333344 / 433824205) * (windowLev s (t 68)) +
        (256427939101440323323 / 15140690192983425070) * a ≤
        (138117638 / 191761097) * (rectangleMix θ η 0 0 (2759 / 638400) (17 / 6650)) +
        (250490861 / 433824205) * (rectangleMix θ η (14001 / 2660000) (823 / 166250) (14001 / 2660000) (823 / 166250)) +
        (183333344 / 433824205) * (rectangleMix θ η (17003 / 3648000) (497 / 114000) (17003 / 3648000) (497 / 114000)) +
        (256427939101440323323 / 15140690192983425070) * a := by
          linarith only [hc0, hc8, hc9]
      _ = rectangleMix θ η (88902783072893001854731 / 1078774176250069036237500) (2038460280110048385632 / 24517594914774296278125) (738086098146357231636973 / 8630193410000552289900000) (22919639924894430051577 / 269693544062517259059375) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (138117638 / 191761097) * hr0 +
    (53643459 / 191761097) * hr1 +
    (1 / 14) * hr2 +
    (1 / 7) * hr3 +
    (1 / 7) * hr4 +
    (1 / 7) * hr5 +
    (1 / 14) * hr6 +
    (26 / 582334238191670195) * hr7 +
    (250490861 / 433824205) * hr8 +
    (183333344 / 433824205) * hr9 +
    (53643459 / 191761097) * hr10 +
    (1 / 7) * hr11 +
    (1 / 7) * hr12 +
    (6 / 7) * hr13 +
    (1 / 14) * hr14 +
    (3 / 14) * hr15 +
    (1 / 2) * hr16 +
    (1 / 14) * hr17 + hcost

theorem windowBatch03 : Range (3941 / 912000) (11 / 2375) :=
  (Range.join
    (Range.join
      windowCell015
      windowCell016)
    (Range.join
      windowCell017
      (Range.join
        windowCell018
        windowCell019)))

end Erdos361.Row22
