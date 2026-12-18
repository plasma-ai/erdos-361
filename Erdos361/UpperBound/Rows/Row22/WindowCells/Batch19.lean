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
theorem windowCell095 : Range (7 / 400) (9 / 500) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (89 / 400) + 0 * s + (37 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (3 / 2240) 0 := by
    have he : s - τ = (-89 / 400) + 1 * s + (-37 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-89 / 400) 1 (-37 / 4)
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
  have hr4 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr5 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hc6 : windowLev s (t 17) ≤ rectangleMix θ η (217 / 31200) (579 / 91000) (217 / 31200) (579 / 91000) := by
    have he : t 17 = (89 / 400) + 0 * s + (-31 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (89 / 400) 0 (-31 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨139, 1599⟩) (B := ⟨217, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨83, 999⟩) (B := ⟨579, 90999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨139, 1599⟩) (B := ⟨217, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨83, 999⟩) (B := ⟨579, 90999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 17) ≤ windowLev s (t 17) := by
    exact profile_le_windowLev (t := t 17) hP h420 hs₁ hs₂ ha.le hex
  have hc7 : windowLev s (t 18) ≤ rectangleMix θ η (173 / 38400) (13 / 3200) (173 / 38400) (13 / 3200) := by
    have he : t 18 = (89 / 400) + 0 * s + (-35 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (89 / 400) 0 (-35 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨111, 1599⟩) (B := ⟨173, 38399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨13, 199⟩) (B := ⟨13, 3199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨111, 1599⟩) (B := ⟨173, 38399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨13, 199⟩) (B := ⟨13, 3199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 18) ≤ windowLev s (t 18) := by
    exact profile_le_windowLev (t := t 18) hP h420 hs₁ hs₂ ha.le hex
  have hr8 : (P (t 13) - P (t 14)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 13) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 10) - P (t 11)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 10) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 0) - P (t 2)) + (P (t 16) - P (t 18)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      2 0 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr11 : (P (t 0) - P (t 3)) + (P (t 14) - P (t 17)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 2) - P (t 5)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 2 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 3) - P (t 6)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 5) - P (t 8)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 5 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 6) - P (t 9)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (731174461 / 248639327) * (max 0 (s - τ)) +
      (10 / 11) * (windowLev s (t 17)) +
      (1 / 11) * (windowLev s (t 18)) +
      (47 / 11) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (731174461 / 248639327) * (max 0 (s - τ)) +
        (10 / 11) * (windowLev s (t 17)) +
        (1 / 11) * (windowLev s (t 18)) +
        (47 / 11) * a ≤
        (731174461 / 248639327) * (rectangleMix θ η 0 0 (3 / 2240) 0) +
        (10 / 11) * (rectangleMix θ η (217 / 31200) (579 / 91000) (217 / 31200) (579 / 91000)) +
        (1 / 11) * (rectangleMix θ η (173 / 38400) (13 / 3200) (173 / 38400) (13 / 3200)) +
        (47 / 11) * a := by
          linarith only [hc0, hc6, hc7]
      _ = rectangleMix θ η (149187 / 1830400) (1330331 / 16016000) (272203240690803 / 3185765968985600) (1330331 / 16016000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (731174461 / 248639327) * hr0 +
    (1 / 11) * hr1 +
    (1 / 11) * hr2 +
    (1 / 11) * hr3 +
    (1 / 11) * hr4 +
    (1 / 11) * hr5 +
    (10 / 11) * hr6 +
    (1 / 11) * hr7 +
    (1 / 11) * hr8 +
    (1 / 11) * hr9 +
    (1 / 11) * hr10 +
    (10 / 11) * hr11 +
    (2 / 11) * hr12 +
    (8 / 11) * hr13 +
    (4 / 11) * hr14 +
    (6 / 11) * hr15 +
    (482535134 / 248639327) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell096 : Range (9 / 500) (37 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + (1 / 8) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : s - τ = 0 + 0 * s + (-1 / 8) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 (-1 / 8)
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
  have hr4 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr5 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr6 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr7 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hc8 : max 0 ((t 20) - a) ≤ rectangleMix θ η (41 / 12000) 0 (279 / 28000) 0 := by
    have he : (t 20) - a = 0 + 1 * s + (-167 / 8) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-167 / 8)
    norm_num [max_def] at h ⊢
    exact h
  have hr8 : P (t 20) - P (t 21) ≤ max 0 ((t 20) - a) := by
    have h := windowPrefix_le_site (t := (t 20)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 20) - a)
    have hw : windowMass P a (t 20) ≤ max 0 ((t 20) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc9 : windowLev s (t 17) ≤ rectangleMix θ η (667 / 126000) (323 / 76800) (3167 / 509600) (121 / 24000) := by
    have he : t 17 = 0 + 1 * s + (-135 / 8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-135 / 8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨181, 2399⟩) (B := ⟨667, 125999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨643, 9599⟩) (B := ⟨323, 76799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨459, 5599⟩) (B := ⟨3167, 509599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1647, 22399⟩) (B := ⟨121, 23999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 17) ≤ windowLev s (t 17) := by
    exact profile_le_windowLev (t := t 17) hP h420 hs₁ hs₂ ha.le hex
  have hc10 : max 0 (t 21 - a) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 21 - a = 0 + 1 * s + (-175 / 8) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-175 / 8)
    norm_num [max_def] at h ⊢
    exact h
  have hr10 : P (t 21) ≤ max 0 (t 21 - a) := by
    exact windowPrefix_le_site hP
  have hr11 : (P (t 0) - P (t 1)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 17)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 17) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 1) - P (t 2)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 1) (t 16)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 16) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 13) - P (t 14)) + (P (t 4) - P (t 5)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 13) (t 4)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 4) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 10) - P (t 11)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 10) (t 7)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 7) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 0) - P (t 3)) + (P (t 14) - P (t 17)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 2) - P (t 5)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 2 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 3) - P (t 6)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 5) - P (t 8)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 5 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr19 : (P (t 6) - P (t 9)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (1 / 33) * (max 0 ((t 20) - a)) +
      (32 / 33) * (windowLev s (t 17)) +
      (1 / 33) * (max 0 (t 21 - a)) +
      (47 / 11) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (1 / 33) * (max 0 ((t 20) - a)) +
        (32 / 33) * (windowLev s (t 17)) +
        (1 / 33) * (max 0 (t 21 - a)) +
        (47 / 11) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (1 / 33) * (rectangleMix θ η (41 / 12000) 0 (279 / 28000) 0) +
        (32 / 33) * (rectangleMix θ η (667 / 126000) (323 / 76800) (3167 / 509600) (121 / 24000)) +
        (1 / 33) * (rectangleMix θ η 0 0 0 0) +
        (47 / 11) * a := by
          linarith only [hc0, hc8, hc9, hc10]
      _ = rectangleMix θ η (5465 / 66528) (32917 / 396000) (6998933 / 84084000) (16619 / 198000) := by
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
    (2 / 33) * hr6 +
    (1 / 33) * hr7 +
    (1 / 33) * hr8 +
    (32 / 33) * hr9 +
    (1 / 33) * hr10 +
    (1 / 11) * hr11 +
    (1 / 11) * hr12 +
    (1 / 11) * hr13 +
    (1 / 11) * hr14 +
    (10 / 11) * hr15 +
    (2 / 11) * hr16 +
    (8 / 11) * hr17 +
    (4 / 11) * hr18 +
    (6 / 11) * hr19 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell097 : Range (37 / 2000) (19 / 1000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (29 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (89 / 56000) 0 := by
    have he : s - τ = (-1 / 4) + 1 * s + (-29 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-29 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 3) - P (t 4) ≤ P (t 2) - P (t 3) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 2
  have hr2 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr3 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr4 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr5 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr6 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr7 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr8 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hc9 : windowLev s (t 16) ≤ rectangleMix θ η (223 / 31200) (101 / 15600) (223 / 31200) (101 / 15600) := by
    have he : t 16 = (1 / 4) + 0 * s + (-35 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-35 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨141, 1599⟩) (B := ⟨223, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨67, 799⟩) (B := ⟨101, 15599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨141, 1599⟩) (B := ⟨223, 31199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨67, 799⟩) (B := ⟨101, 15599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 16) ≤ windowLev s (t 16) := by
    exact profile_le_windowLev (t := t 16) hP h420 hs₁ hs₂ ha.le hex
  have hc10 : windowLev s (t 17) ≤ rectangleMix θ η (871 / 192000) (259 / 64000) (871 / 192000) (259 / 64000) := by
    have he : t 17 = (1 / 4) + 0 * s + (-39 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-39 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨557, 7999⟩) (B := ⟨871, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨259, 3999⟩) (B := ⟨259, 63999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨557, 7999⟩) (B := ⟨871, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨259, 3999⟩) (B := ⟨259, 63999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr10 : P (t 17) ≤ windowLev s (t 17) := by
    exact profile_le_windowLev (t := t 17) hP h420 hs₁ hs₂ ha.le hex
  have hr11 : (P (t 0) - P (t 1)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (89 / 200) (3 / 200) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 0) (t 16)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 16) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 0) - P (t 3)) + (P (t 13) - P (t 16)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 1) - P (t 4)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 1 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 2) - P (t 5)) + (P (t 11) - P (t 14)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 2 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 3) - P (t 6)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 4) - P (t 7)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 4 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 5) - P (t 8)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 5 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr18 : (P (t 6) - P (t 9)) + (P (t 7) - P (t 10)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (1158366810 / 491691457) * (max 0 (s - τ)) +
      (15 / 17) * (windowLev s (t 16)) +
      (2 / 17) * (windowLev s (t 17)) +
      (137 / 34) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (1158366810 / 491691457) * (max 0 (s - τ)) +
        (15 / 17) * (windowLev s (t 16)) +
        (2 / 17) * (windowLev s (t 17)) +
        (137 / 34) * a ≤
        (1158366810 / 491691457) * (rectangleMix θ η 0 0 (89 / 56000) 0) +
        (15 / 17) * (rectangleMix θ η (223 / 31200) (101 / 15600) (223 / 31200) (101 / 15600)) +
        (2 / 17) * (rectangleMix θ η (871 / 192000) (259 / 64000) (871 / 192000) (259 / 64000)) +
        (137 / 34) * a := by
          linarith only [hc0, hc9, hc10]
      _ = rectangleMix θ η (1726651 / 21216000) (34423 / 416000) (6216263822874229 / 73022081661984000) (34423 / 416000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (1158366810 / 491691457) * hr0 +
    (2 / 17) * hr1 +
    (2 / 17) * hr2 +
    (1 / 17) * hr3 +
    (2 / 17) * hr4 +
    (2 / 17) * hr5 +
    (2 / 17) * hr6 +
    (2 / 17) * hr7 +
    (2 / 17) * hr8 +
    (15 / 17) * hr9 +
    (2 / 17) * hr10 +
    (2 / 17) * hr11 +
    (15 / 17) * hr12 +
    (2 / 17) * hr13 +
    (2 / 17) * hr14 +
    (11 / 17) * hr15 +
    (4 / 17) * hr16 +
    (4 / 17) * hr17 +
    (7 / 17) * hr18 +
    (666675353 / 491691457) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell098 : Range (19 / 1000) (39 / 2000) := by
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
  have hr1 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hc2 : max 0 ((t 19) - a) ≤ rectangleMix θ η 0 0 (1 / 175) 0 := by
    have he : (t 19) - a = 0 + 1 * s + (-20) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-20)
    norm_num [max_def] at h ⊢
    exact h
  have hr2 : P (t 19) - P (t 20) ≤ max 0 ((t 19) - a) := by
    have h := windowPrefix_le_site (t := (t 19)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 19) - a)
    have hw : windowMass P a (t 19) ≤ max 0 ((t 19) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc3 : windowLev s (t 16) ≤ rectangleMix θ η (1657 / 315000) (203 / 48000) (492 / 79625) (19 / 3750) := by
    have he : t 16 = 0 + 1 * s + (-16) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-16)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨451, 5999⟩) (B := ⟨1657, 314999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨403, 5999⟩) (B := ⟨203, 47999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨143, 1749⟩) (B := ⟨492, 79624⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨129, 1749⟩) (B := ⟨19, 3749⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 16) ≤ windowLev s (t 16) := by
    exact profile_le_windowLev (t := t 16) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 0) - P (t 1)) + (P (t 14) - P (t 15)) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 0)) (v := (t 14))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inr (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 0) + windowMass P a (t 14) ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 3)) + (P (t 13) - P (t 16)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 1) - P (t 4)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 1 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 3) - P (t 6)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 4) - P (t 7)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 4 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr9 : (P (t 6) - P (t 9)) + (P (t 7) - P (t 10)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 7 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus19 : P (t 20) ≤ P (t 19) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 19 ≤ 20))
  have hcost : 1 * (max 0 (s - τ)) +
      (74629 / 174720) * (max 0 ((t 19) - a)) +
      1 * (windowLev s (t 16)) +
      (209 / 52) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (74629 / 174720) * (max 0 ((t 19) - a)) +
        1 * (windowLev s (t 16)) +
        (209 / 52) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (74629 / 174720) * (rectangleMix θ η 0 0 (1 / 175) 0) +
        1 * (rectangleMix θ η (1657 / 315000) (203 / 48000) (492 / 79625) (19 / 3750)) +
        (209 / 52) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (1337029 / 16380000) (793 / 9600) (5711 / 67200) (10013 / 120000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 2) * hr1 +
    (74629 / 174720) * hr2 +
    1 * hr3 +
    (1 / 2) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 +
    (1 / 2) * hr9 +
    (74629 / 174720) * hsurplus19 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell099 : Range (39 / 2000) (1 / 50) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (27 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (229 / 56000) (1 / 1400) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-27 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-27 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 15) ≤ rectangleMix θ η (1139 / 156000) (1 / 150) (1139 / 156000) (1 / 150) := by
    have he : t 15 = (1 / 4) + 0 * s + (-33 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-33 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨713, 7999⟩) (B := ⟨1139, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨17, 199⟩) (B := ⟨1, 149⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨713, 7999⟩) (B := ⟨1139, 155999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨17, 199⟩) (B := ⟨1, 149⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 15) ≤ windowLev s (t 15) := by
    exact profile_le_windowLev (t := t 15) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 3)) + (P (t 12) - P (t 15)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 0 12 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 3) - P (t 6)) + (P (t 9) - P (t 12)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 3 9 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 6) - P (t 9)) + (P (t 6) - P (t 9)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (89 / 200)) (lo := (3 / 200)) (τ := τ)
      3 6 6 (by decide) hP hclass hs₁ hs₂ ha hex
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
        1 * (rectangleMix θ η 0 0 (229 / 56000) (1 / 1400)) +
        1 * (rectangleMix θ η (1139 / 156000) (1 / 150) (1139 / 156000) (1 / 150)) +
        (15 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (25093 / 312000) (49 / 600) (92291 / 1092000) (173 / 2100) := by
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

theorem windowBatch19 : Range (7 / 400) (1 / 50) :=
  (Range.join
    (Range.join
      windowCell095
      windowCell096)
    (Range.join
      windowCell097
      (Range.join
        windowCell098
        windowCell099)))

end Erdos361.Row22
