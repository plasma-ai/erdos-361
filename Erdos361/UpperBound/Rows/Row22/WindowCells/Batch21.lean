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
theorem windowCell105 : Range (9 / 400) (181 / 8000) := by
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
  have hc1 : windowLev s (t 14) ≤ rectangleMix θ η (77 / 19200) (749 / 192000) (157 / 33600) (2993 / 672000) := by
    have he : t 14 = 0 + 1 * s + (-14) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-14)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨77, 1199⟩) (B := ⟨77, 19199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨749, 11999⟩) (B := ⟨749, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨99, 1399⟩) (B := ⟨157, 33599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1931, 27999⟩) (B := ⟨2993, 671999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 14) ≤ windowLev s (t 14) := by
    exact profile_le_windowLev (t := t 14) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 13) - P (t 14)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 13)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 13) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 12) - P (t 13)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 12)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 12) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 11) - P (t 12)) + (P (t 2) - P (t 3)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 11) (t 2)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 2) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 10) - P (t 11)) + (P (t 3) - P (t 4)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 10) (t 3)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 3) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 9)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 9) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 5) (t 8)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 8) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 6) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 14)) +
      (7 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 14)) +
        (7 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (77 / 19200) (749 / 192000) (157 / 33600) (2993 / 672000)) +
        (7 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (1589 / 19200) (15953 / 192000) (2803 / 33600) (56207 / 672000) := by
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
    1 * hr6 +
    1 * hr7 +
    1 * hr8 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell106 : Range (181 / 8000) (91 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + (-1 / 8) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (181 / 64000) (91 / 32000) (181 / 64000) (91 / 32000) := by
    have he : s - τ = 0 + 0 * s + (1 / 8) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 (1 / 8)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 2) - P (t 3) ≤ P (t 1) - P (t 2) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 1
  have hr2 : P (t 4) - P (t 5) ≤ P (t 3) - P (t 4) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 3
  have hr3 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr4 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr5 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hc6 : windowLev s (t 13) ≤ rectangleMix θ η (21841 / 3494400) (10511 / 1747200) (12659 / 1747200) (6109 / 873600) := by
    have he : t 13 = 0 + 1 * s + (-105 / 8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-105 / 8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3157, 38399⟩) (B := ⟨21841, 3494399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1547, 19199⟩) (B := ⟨10511, 1747199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨7953, 89599⟩) (B := ⟨12659, 1747199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨3903, 44799⟩) (B := ⟨6109, 873599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 13) ≤ windowLev s (t 13) := by
    exact profile_le_windowLev (t := t 13) hP h420 hs₁ hs₂ ha.le hex
  have hc7 : windowLev s (t 14) ≤ rectangleMix θ η (11441 / 3072000) (5551 / 1536000) (29629 / 7168000) (14419 / 3584000) := by
    have he : t 14 = 0 + 1 * s + (-113 / 8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-113 / 8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨11441, 191999⟩) (B := ⟨11441, 3071999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨5551, 95999⟩) (B := ⟨5551, 1535999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨29629, 447999⟩) (B := ⟨29629, 7167999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨14419, 223999⟩) (B := ⟨14419, 3583999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 14) ≤ windowLev s (t 14) := by
    exact profile_le_windowLev (t := t 14) hP h420 hs₁ hs₂ ha.le hex
  have hr8 : (P (t 0) - P (t 2)) + (P (t 11) - P (t 13)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr9 : (P (t 1) - P (t 3)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 1 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr10 : (P (t 2) - P (t 4)) + (P (t 9) - P (t 11)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr11 : (P (t 3) - P (t 5)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 3 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr12 : (P (t 4) - P (t 6)) + (P (t 7) - P (t 9)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr13 : (P (t 5) - P (t 7)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 5 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr14 : (P (t 0) - P (t 2)) + (P (t 12) - P (t 14)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (10 / 11) * (windowLev s (t 13)) +
      (1 / 11) * (windowLev s (t 14)) +
      (36 / 11) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (10 / 11) * (windowLev s (t 13)) +
        (1 / 11) * (windowLev s (t 14)) +
        (36 / 11) * a ≤
        1 * (rectangleMix θ η (181 / 64000) (91 / 32000) (181 / 64000) (91 / 32000)) +
        (10 / 11) * (rectangleMix θ η (21841 / 3494400) (10511 / 1747200) (12659 / 1747200) (6109 / 873600)) +
        (1 / 11) * (rectangleMix θ η (11441 / 3072000) (5551 / 1536000) (29629 / 7168000) (14419 / 3584000)) +
        (36 / 11) * a := by
          linarith only [hc0, hc6, hc7]
      _ = rectangleMix θ η (254905723 / 3075072000) (127762853 / 1537536000) (257801723 / 3075072000) (129185653 / 1537536000) := by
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
    (1 / 11) * hr2 +
    (1 / 11) * hr3 +
    (1 / 11) * hr4 +
    (1 / 11) * hr5 +
    (10 / 11) * hr6 +
    (1 / 11) * hr7 +
    (10 / 11) * hr8 +
    (1 / 11) * hr9 +
    (9 / 11) * hr10 +
    (3 / 11) * hr11 +
    (7 / 11) * hr12 +
    (5 / 11) * hr13 +
    (1 / 11) * hr14 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell107 : Range (91 / 4000) (23 / 1000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (23 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (549 / 112000) (97 / 28000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-23 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-23 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 13) ≤ rectangleMix θ η (2083 / 312000) (2329 / 364000) (2083 / 312000) (2329 / 364000) := by
    have he : t 13 = (1 / 4) + 0 * s + (-29 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-29 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1361, 15999⟩) (B := ⟨2083, 311999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨333, 3999⟩) (B := ⟨2329, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1361, 15999⟩) (B := ⟨2083, 311999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨333, 3999⟩) (B := ⟨2329, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 13) ≤ windowLev s (t 13) := by
    exact profile_le_windowLev (t := t 13) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 11) - P (t 13)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 5) - P (t 7)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 5 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 0) - P (t 3)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 0 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 2) - P (t 5)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 2 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 3) - P (t 6)) + (P (t 7) - P (t 10)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 3 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 13)) +
      (13 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 13)) +
        (13 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 (549 / 112000) (97 / 28000)) +
        1 * (rectangleMix θ η (2083 / 312000) (2329 / 364000) (2083 / 312000) (2329 / 364000)) +
        (13 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (50303 / 624000) (14769 / 182000) (93383 / 1092000) (30799 / 364000) := by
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
    (1 / 2) * hr5 +
    (1 / 2) * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell108 : Range (23 / 1000) (47 / 2000) := by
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
  have hr1 : P (t 2) - P (t 3) ≤ P (t 1) - P (t 2) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 1
  have hr2 : P (t 4) - P (t 5) ≤ P (t 3) - P (t 4) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 3
  have hr3 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr4 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr5 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hc6 : windowLev s (t 13) ≤ rectangleMix θ η (3253 / 546000) (797 / 157500) (473 / 68250) (7599 / 1274000) := by
    have he : t 13 = 0 + 1 * s + (-13) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-13)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨481, 5999⟩) (B := ⟨3253, 545999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨221, 2999⟩) (B := ⟨797, 157499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨607, 6999⟩) (B := ⟨473, 68249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1123, 13999⟩) (B := ⟨7599, 1273999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 13) ≤ windowLev s (t 13) := by
    exact profile_le_windowLev (t := t 13) hP h420 hs₁ hs₂ ha.le hex
  have hc7 : windowLev s (t 14) ≤ rectangleMix θ η (343 / 96000) (301 / 96000) (223 / 56000) (397 / 112000) := by
    have he : t 14 = 0 + 1 * s + (-14) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-14)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨343, 5999⟩) (B := ⟨343, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨301, 5999⟩) (B := ⟨301, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨223, 3499⟩) (B := ⟨223, 55999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨397, 6999⟩) (B := ⟨397, 111999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 14) ≤ windowLev s (t 14) := by
    exact profile_le_windowLev (t := t 14) hP h420 hs₁ hs₂ ha.le hex
  have hr8 : (P (t 0) - P (t 2)) + (P (t 11) - P (t 13)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr9 : (P (t 1) - P (t 3)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 1 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr10 : (P (t 2) - P (t 4)) + (P (t 9) - P (t 11)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr11 : (P (t 3) - P (t 5)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 3 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr12 : (P (t 4) - P (t 6)) + (P (t 7) - P (t 9)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr13 : (P (t 5) - P (t 7)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 5 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr14 : (P (t 0) - P (t 2)) + (P (t 12) - P (t 14)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (10 / 11) * (windowLev s (t 13)) +
      (1 / 11) * (windowLev s (t 14)) +
      (36 / 11) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (10 / 11) * (windowLev s (t 13)) +
        (1 / 11) * (windowLev s (t 14)) +
        (36 / 11) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (10 / 11) * (rectangleMix θ η (3253 / 546000) (797 / 157500) (473 / 68250) (7599 / 1274000)) +
        (1 / 11) * (rectangleMix θ η (343 / 96000) (301 / 96000) (223 / 56000) (397 / 112000)) +
        (36 / 11) * a := by
          linarith only [hc0, hc6, hc7]
      _ = rectangleMix θ η (7785101 / 96096000) (1813873 / 22176000) (1968409 / 24024000) (9266479 / 112112000) := by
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
    (1 / 11) * hr2 +
    (1 / 11) * hr3 +
    (1 / 11) * hr4 +
    (1 / 11) * hr5 +
    (10 / 11) * hr6 +
    (1 / 11) * hr7 +
    (10 / 11) * hr8 +
    (1 / 11) * hr9 +
    (9 / 11) * hr10 +
    (3 / 11) * hr11 +
    (7 / 11) * hr12 +
    (5 / 11) * hr13 +
    (1 / 11) * hr14 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell109 : Range (47 / 2000) (3 / 125) := by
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
  have hr1 : P (t 2) - P (t 3) ≤ P (t 1) - P (t 2) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 1
  have hr2 : P (t 4) - P (t 5) ≤ P (t 3) - P (t 4) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 3
  have hr3 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr4 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr5 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr6 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hc7 : max 0 ((t 15) - a) ≤ rectangleMix θ η (19 / 6000) 0 (17 / 1750) (3 / 1750) := by
    have he : (t 15) - a = 0 + 1 * s + (-16) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-16)
    norm_num [max_def] at h ⊢
    exact h
  have hr7 : P (t 15) - P (t 16) ≤ max 0 ((t 15) - a) := by
    have h := windowPrefix_le_site (t := (t 15)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 15) - a)
    have hw : windowMass P a (t 15) ≤ max 0 ((t 15) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc8 : windowLev s (t 13) ≤ rectangleMix θ η (797 / 157500) (203 / 48000) (7599 / 1274000) (19 / 3750) := by
    have he : t 13 = 0 + 1 * s + (-13) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-13)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨221, 2999⟩) (B := ⟨797, 157499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨403, 5999⟩) (B := ⟨203, 47999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1123, 13999⟩) (B := ⟨7599, 1273999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨129, 1749⟩) (B := ⟨19, 3749⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 13) ≤ windowLev s (t 13) := by
    exact profile_le_windowLev (t := t 13) hP h420 hs₁ hs₂ ha.le hex
  have hc9 : max 0 (t 16 - a) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 16 - a = 0 + 1 * s + (-17) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-17)
    norm_num [max_def] at h ⊢
    exact h
  have hr9 : P (t 16) ≤ max 0 (t 16 - a) := by
    exact windowPrefix_le_site hP
  have hr10 : (P (t 0) - P (t 2)) + (P (t 11) - P (t 13)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr11 : (P (t 1) - P (t 3)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 1 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr12 : (P (t 2) - P (t 4)) + (P (t 9) - P (t 11)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr13 : (P (t 3) - P (t 5)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 3 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr14 : (P (t 4) - P (t 6)) + (P (t 7) - P (t 9)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr15 : (P (t 5) - P (t 7)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 5 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr16 : (P (t 0) - P (t 2)) + (P (t 12) - P (t 14)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (1 / 22) * (max 0 ((t 15) - a)) +
      (21 / 22) * (windowLev s (t 13)) +
      (1 / 22) * (max 0 (t 16 - a)) +
      (36 / 11) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (1 / 22) * (max 0 ((t 15) - a)) +
        (21 / 22) * (windowLev s (t 13)) +
        (1 / 22) * (max 0 (t 16 - a)) +
        (36 / 11) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (1 / 22) * (rectangleMix θ η (19 / 6000) 0 (17 / 1750) (3 / 1750)) +
        (21 / 22) * (rectangleMix θ η (797 / 157500) (203 / 48000) (7599 / 1274000) (19 / 3750)) +
        (1 / 22) * (rectangleMix θ η 0 0 0 0) +
        (36 / 11) * a := by
          linarith only [hc0, hc7, hc8, hc9]
      _ = rectangleMix θ η (4913 / 60000) (29069 / 352000) (332509 / 4004000) (8033 / 96250) := by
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
    (1 / 11) * hr2 +
    (1 / 11) * hr3 +
    (1 / 11) * hr4 +
    (1 / 11) * hr5 +
    (1 / 22) * hr6 +
    (1 / 22) * hr7 +
    (21 / 22) * hr8 +
    (1 / 22) * hr9 +
    (10 / 11) * hr10 +
    (1 / 11) * hr11 +
    (9 / 11) * hr12 +
    (3 / 11) * hr13 +
    (7 / 11) * hr14 +
    (5 / 11) * hr15 +
    (1 / 11) * hr16 + hcost

theorem windowBatch21 : Range (9 / 400) (3 / 125) :=
  (Range.join
    (Range.join
      windowCell105
      windowCell106)
    (Range.join
      windowCell107
      (Range.join
        windowCell108
        windowCell109)))

end Erdos361.Row22
