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
theorem windowCell090 : Range (3 / 200) (31 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (35 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1 / 224) (1 / 11200) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-35 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-35 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 20) ≤ rectangleMix θ η (89 / 14560) (149 / 28000) (89 / 14560) (149 / 28000) := by
    have he : t 20 = (1 / 4) + 0 * s + (-45 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-45 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨13, 159⟩) (B := ⟨89, 14559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨121, 1599⟩) (B := ⟨149, 27999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨13, 159⟩) (B := ⟨89, 14559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨121, 1599⟩) (B := ⟨149, 27999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 20) ≤ windowLev s (t 20) := by
    exact profile_le_windowLev (t := t 20) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 5)) + (P (t 15) - P (t 20)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      5 0 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 5) - P (t 10)) + (P (t 10) - P (t 15)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      5 5 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 20)) +
      5 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 20)) +
        5 * a ≤
        1 * (rectangleMix θ η 0 0 (1 / 224) (1 / 11200)) +
        1 * (rectangleMix θ η (89 / 14560) (149 / 28000) (89 / 14560) (149 / 28000)) +
        5 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (1181 / 14560) (2319 / 28000) (89 / 1040) (4643 / 56000) := by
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

set_option maxHeartbeats 8000000 in
theorem windowCell091 : Range (31 / 2000) (2 / 125) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (89 / 400) + 0 * s + (41 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (243 / 56000) 0 := by
    have he : s - τ = (-89 / 400) + 1 * s + (-41 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-89 / 400) 1 (-41 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 3) - P (t 4) ≤ P (t 2) - P (t 3) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 2
  have hr2 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr3 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr4 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr5 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr6 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr7 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr8 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr9 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hc10 : windowLev s (t 19) ≤ rectangleMix θ η (217 / 31200) (229 / 36400) (217 / 31200) (229 / 36400) := by
    have he : t 19 = (89 / 400) + 0 * s + (-35 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (89 / 400) 0 (-35 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨139, 1599⟩) (B := ⟨217, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨33, 399⟩) (B := ⟨229, 36399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨139, 1599⟩) (B := ⟨217, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨33, 399⟩) (B := ⟨229, 36399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr10 : P (t 19) ≤ windowLev s (t 19) := by
    exact profile_le_windowLev (t := t 19) hP h420 hs₁ hs₂ ha.le hex
  have hc11 : windowLev s (t 20) ≤ rectangleMix θ η (913 / 192000) (133 / 32000) (913 / 192000) (133 / 32000) := by
    have he : t 20 = (89 / 400) + 0 * s + (-39 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (89 / 400) 0 (-39 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨571, 7999⟩) (B := ⟨913, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨133, 1999⟩) (B := ⟨133, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨571, 7999⟩) (B := ⟨913, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨133, 1999⟩) (B := ⟨133, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr11 : P (t 20) ≤ windowLev s (t 20) := by
    exact profile_le_windowLev (t := t 20) hP h420 hs₁ hs₂ ha.le hex
  have hr12 : (P (t 0) - P (t 1)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 19)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 19) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 0) - P (t 3)) + (P (t 16) - P (t 19)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 1) - P (t 4)) + (P (t 15) - P (t 18)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 1 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 2) - P (t 5)) + (P (t 14) - P (t 17)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 2 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 3) - P (t 6)) + (P (t 13) - P (t 16)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 4) - P (t 7)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 4 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 5) - P (t 8)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 5 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr19 : (P (t 6) - P (t 9)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr20 : (P (t 7) - P (t 10)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 7 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr21 : (P (t 8) - P (t 11)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 8 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (9 / 10) * (windowLev s (t 19)) +
      (1 / 10) * (windowLev s (t 20)) +
      (191 / 40) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (9 / 10) * (windowLev s (t 19)) +
        (1 / 10) * (windowLev s (t 20)) +
        (191 / 40) * a ≤
        1 * (rectangleMix θ η 0 0 (243 / 56000) 0) +
        (9 / 10) * (rectangleMix θ η (217 / 31200) (229 / 36400) (217 / 31200) (229 / 36400)) +
        (1 / 10) * (rectangleMix θ η (913 / 192000) (133 / 32000) (913 / 192000) (133 / 32000)) +
        (191 / 40) * a := by
          linarith only [hc0, hc10, hc11]
      _ = rectangleMix θ η (2015461 / 24960000) (2401751 / 29120000) (14866387 / 174720000) (2401751 / 29120000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 10) * hr1 +
    (1 / 10) * hr2 +
    (1 / 10) * hr3 +
    (1 / 10) * hr4 +
    (1 / 10) * hr5 +
    (1 / 10) * hr6 +
    (1 / 10) * hr7 +
    (1 / 10) * hr8 +
    (1 / 10) * hr9 +
    (9 / 10) * hr10 +
    (1 / 10) * hr11 +
    (1 / 10) * hr12 +
    (9 / 10) * hr13 +
    (1 / 10) * hr14 +
    (1 / 10) * hr15 +
    (7 / 10) * hr16 +
    (1 / 5) * hr17 +
    (1 / 5) * hr18 +
    (1 / 2) * hr19 +
    (3 / 10) * hr20 +
    (3 / 20) * hr21 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell092 : Range (2 / 125) (33 / 2000) := by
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
  have hc1 : max 0 ((t 23) - a) ≤ rectangleMix θ η 0 0 (3 / 1750) 0 := by
    have he : (t 23) - a = 0 + 1 * s + (-24) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-24)
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : P (t 23) - P (t 24) ≤ max 0 ((t 23) - a) := by
    have h := windowPrefix_le_site (t := (t 23)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 23) - a)
    have hw : windowMass P a (t 23) ≤ max 0 ((t 23) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc2 : windowLev s (t 19) ≤ rectangleMix θ η (1657 / 315000) (197 / 48000) (492 / 79625) (73 / 15000) := by
    have he : t 19 = 0 + 1 * s + (-19) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-19)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨451, 5999⟩) (B := ⟨1657, 314999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨197, 2999⟩) (B := ⟨197, 47999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨143, 1749⟩) (B := ⟨492, 79624⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1011, 13999⟩) (B := ⟨73, 14999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 19) ≤ windowLev s (t 19) := by
    exact profile_le_windowLev (t := t 19) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : max 0 (t 22 - a) ≤ rectangleMix θ η (67 / 6000) 0 (31 / 1750) (87 / 14000) := by
    have he : t 22 - a = 0 + 1 * s + (-23) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-23)
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 22) ≤ max 0 (t 22 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 3)) + (P (t 16) - P (t 19)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 3) - P (t 6)) + (P (t 13) - P (t 16)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 6) - P (t 9)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 7) - P (t 10)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 7 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 3) - P (t 7)) + (P (t 12) - P (t 16)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      4 3 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 24)
  have hsurplus22 : P (t 23) ≤ P (t 22) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 22 ≤ 23))
  have hsurplus23 : P (t 24) ≤ P (t 23) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 23 ≤ 24))
  have hcost : 1 * (max 0 (s - τ)) +
      (133053216 / 305086153) * (max 0 ((t 23) - a)) +
      1 * (windowLev s (t 19)) +
      (6143 / 56280) * (max 0 (t 22 - a)) +
      (19 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (133053216 / 305086153) * (max 0 ((t 23) - a)) +
        1 * (windowLev s (t 19)) +
        (6143 / 56280) * (max 0 (t 22 - a)) +
        (19 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (133053216 / 305086153) * (rectangleMix θ η 0 0 (3 / 1750) 0) +
        1 * (rectangleMix θ η (1657 / 315000) (197 / 48000) (492 / 79625) (73 / 15000)) +
        (6143 / 56280) * (rectangleMix θ η (67 / 6000) 0 (31 / 1750) (87 / 14000)) +
        (19 / 4) * a := by
          linarith only [hc0, hc1, hc2, hc3]
      _ = rectangleMix θ η (3959 / 48000) (3959 / 48000) (33148327666588397 / 390623157716610000) (13224443 / 157584000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (133053216 / 305086153) * hr1 +
    1 * hr2 +
    (6143 / 56280) * hr3 +
    1 * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 +
    (6143 / 56280) * hRemainder +
    (6143 / 56280) * hsurplus22 +
    (9362379234359 / 17170248690840) * hsurplus23 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell093 : Range (33 / 2000) (17 / 1000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (89 / 400) + 0 * s + (39 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (131 / 56000) 0 := by
    have he : s - τ = (-89 / 400) + 1 * s + (-39 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-89 / 400) 1 (-39 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 18) ≤ rectangleMix θ η (1073 / 156000) (2277 / 364000) (1073 / 156000) (2277 / 364000) := by
    have he : t 18 = (89 / 400) + 0 * s + (-33 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (89 / 400) 0 (-33 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨691, 7999⟩) (B := ⟨1073, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨329, 3999⟩) (B := ⟨2277, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨691, 7999⟩) (B := ⟨1073, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨329, 3999⟩) (B := ⟨2277, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 18) ≤ windowLev s (t 18) := by
    exact profile_le_windowLev (t := t 18) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 3)) + (P (t 15) - P (t 18)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 3) - P (t 6)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 6) - P (t 9)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (2918 / 1703) * (max 0 (s - τ)) +
      1 * (windowLev s (t 18)) +
      (9 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (2918 / 1703) * (max 0 (s - τ)) +
        1 * (windowLev s (t 18)) +
        (9 / 2) * a ≤
        (2918 / 1703) * (rectangleMix θ η 0 0 (131 / 56000) 0) +
        1 * (rectangleMix θ η (1073 / 156000) (2277 / 364000) (1073 / 156000) (2277 / 364000)) +
        (9 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (791 / 9750) (30123 / 364000) (92969 / 1092000) (30123 / 364000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (2918 / 1703) * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    (1215 / 1703) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell094 : Range (17 / 1000) (7 / 400) := by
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
  have hc1 : windowLev s (t 18) ≤ rectangleMix θ η (1573 / 315000) (77 / 19200) (1877 / 318500) (157 / 33600) := by
    have he : t 18 = 0 + 1 * s + (-18) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-18)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨439, 5999⟩) (B := ⟨1573, 314999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨77, 1199⟩) (B := ⟨77, 19199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨279, 3499⟩) (B := ⟨1877, 318499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨99, 1399⟩) (B := ⟨157, 33599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 18) ≤ windowLev s (t 18) := by
    exact profile_le_windowLev (t := t 18) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 3)) + (P (t 15) - P (t 18)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 3) - P (t 7)) + (P (t 11) - P (t 15)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      4 3 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hr4 : (P (t 7) - P (t 11)) + (P (t 7) - P (t 11)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      4 7 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 18)) +
      (9 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 18)) +
        (9 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (1573 / 315000) (77 / 19200) (1877 / 318500) (157 / 33600)) +
        (9 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (51341 / 630000) (1589 / 19200) (104969 / 1274000) (2803 / 33600) := by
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

theorem windowBatch18 : Range (3 / 200) (7 / 400) :=
  (Range.join
    (Range.join
      windowCell090
      windowCell091)
    (Range.join
      windowCell092
      (Range.join
        windowCell093
        windowCell094)))

end Erdos361.Row22
