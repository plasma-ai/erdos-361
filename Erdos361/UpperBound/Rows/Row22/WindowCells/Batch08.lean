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
theorem windowCell040 : Range (11 / 1600) (7 / 1000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (75 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (1 / 3840) 0 (61 / 8960) (1 / 224) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-75 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-75 / 4)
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
  have hr4 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr5 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr6 : P (t 8) - P (t 9) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 8)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr8 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr9 : P (t 10) - P (t 11) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 10)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 17) - P (t 18) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 17)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 18) - P (t 19) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 18)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr13 : P (t 23) - P (t 24) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 23)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 24) - P (t 25) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 24)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr15 : P (t 25) - P (t 26) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 25)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr16 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr17 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr19 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 37) - P (t 38) ≤ P (t 36) - P (t 37) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 36
  have hr21 : P (t 41) - P (t 42) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 41)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 42) - P (t 43) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 42)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr23 : P (t 43) - P (t 44) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 43)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 44) - P (t 45) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 44)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc25 : windowLev s (t 42) ≤ rectangleMix θ η (931 / 124800) (547 / 78000) (931 / 124800) (547 / 78000) := by
    have he : t 42 = (1 / 4) + 0 * s + (-93 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-93 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨577, 6399⟩) (B := ⟨931, 124799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨349, 3999⟩) (B := ⟨547, 77999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨577, 6399⟩) (B := ⟨931, 124799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨349, 3999⟩) (B := ⟨547, 77999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr25 : P (t 42) ≤ windowLev s (t 42) := by
    exact profile_le_windowLev (t := t 42) hP h420 hs₁ hs₂ ha.le hex
  have hc26 : windowLev s (t 43) ≤ rectangleMix θ η (3729 / 582400) (2173 / 364000) (3729 / 582400) (2173 / 364000) := by
    have he : t 43 = (1 / 4) + 0 * s + (-97 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-97 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨533, 6399⟩) (B := ⟨3729, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨321, 3999⟩) (B := ⟨2173, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨533, 6399⟩) (B := ⟨3729, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨321, 3999⟩) (B := ⟨2173, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr26 : P (t 43) ≤ windowLev s (t 43) := by
    exact profile_le_windowLev (t := t 43) hP h420 hs₁ hs₂ ha.le hex
  have hc27 : windowLev s (t 44) ≤ rectangleMix θ η (1823 / 336000) (1051 / 210000) (1823 / 336000) (1051 / 210000) := by
    have he : t 44 = (1 / 4) + 0 * s + (-101 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-101 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨489, 6399⟩) (B := ⟨1823, 335999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨293, 3999⟩) (B := ⟨1051, 209999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨489, 6399⟩) (B := ⟨1823, 335999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨293, 3999⟩) (B := ⟨1051, 209999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr27 : P (t 44) ≤ windowLev s (t 44) := by
    exact profile_le_windowLev (t := t 44) hP h420 hs₁ hs₂ ha.le hex
  have hc28 : windowLev s (t 45) ≤ rectangleMix θ η (139 / 30720) (53 / 12800) (139 / 30720) (53 / 12800) := by
    have he : t 45 = (1 / 4) + 0 * s + (-105 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-105 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨89, 1279⟩) (B := ⟨139, 30719⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨53, 799⟩) (B := ⟨53, 12799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨89, 1279⟩) (B := ⟨139, 30719⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨53, 799⟩) (B := ⟨53, 12799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr28 : P (t 45) ≤ windowLev s (t 45) := by
    exact profile_le_windowLev (t := t 45) hP h420 hs₁ hs₂ ha.le hex
  have hr29 : (P (t 38) - P (t 39)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 38)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 38) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 41) - P (t 42)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 41)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 41) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 0) - P (t 1)) + (P (t 37) - P (t 38)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 0)) (v := (t 37))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 0) + windowMass P a (t 37) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 1) - P (t 2)) + (P (t 36) - P (t 37)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 1)) (v := (t 36))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 1) + windowMass P a (t 36) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 20) - P (t 21)) + (P (t 20) - P (t 21)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 20)) (v := (t 20))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 20) + windowMass P a (t 20) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 0) - P (t 6)) + (P (t 39) - P (t 45)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      6 0 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr35 : (P (t 0) - P (t 8)) + (P (t 36) - P (t 44)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 0 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr36 : (P (t 0) - P (t 10)) + (P (t 33) - P (t 43)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr37 : (P (t 1) - P (t 11)) + (P (t 32) - P (t 42)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 1 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr38 : (P (t 2) - P (t 12)) + (P (t 31) - P (t 41)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 2 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr39 : (P (t 5) - P (t 15)) + (P (t 28) - P (t 38)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 5 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr40 : (P (t 6) - P (t 16)) + (P (t 27) - P (t 37)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 6 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr41 : (P (t 7) - P (t 17)) + (P (t 26) - P (t 36)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 7 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr42 : (P (t 8) - P (t 18)) + (P (t 25) - P (t 35)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 8 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr43 : (P (t 10) - P (t 20)) + (P (t 23) - P (t 33)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr44 : (P (t 11) - P (t 21)) + (P (t 22) - P (t 32)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 11 22 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr45 : (P (t 12) - P (t 22)) + (P (t 21) - P (t 31)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 12 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr46 : (P (t 15) - P (t 25)) + (P (t 18) - P (t 28)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 15 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr47 : (P (t 16) - P (t 26)) + (P (t 17) - P (t 27)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 16 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr48 : (P (t 11) - P (t 23)) + (P (t 21) - P (t 33)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 11 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 55)
  have hCutoff : 0 ≤ windowMass P a s :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (by linarith only [ha]))
  have hsurplus2 : P (t 6) ≤ P (t 2) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 2 ≤ 6))
  have hsurplus6 : P (t 7) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 7))
  have hsurplus7 : P (t 8) ≤ P (t 7) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 7 ≤ 8))
  have hsurplus9 : P (t 10) ≤ P (t 9) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 9 ≤ 10))
  have hsurplus11 : P (t 16) ≤ P (t 11) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 11 ≤ 16))
  have hsurplus16 : P (t 17) ≤ P (t 16) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 16 ≤ 17))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus21 : P (t 23) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 23))
  have hsurplus26 : P (t 27) ≤ P (t 26) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 26 ≤ 27))
  have hsurplus27 : P (t 32) ≤ P (t 27) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 27 ≤ 32))
  have hsurplus32 : P (t 33) ≤ P (t 32) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 32 ≤ 33))
  have hsurplus33 : P (t 34) ≤ P (t 33) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 33 ≤ 34))
  have hsurplus35 : P (t 36) ≤ P (t 35) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 35 ≤ 36))
  have hsurplus37 : P (t 38) ≤ P (t 37) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 37 ≤ 38))
  have hsurplus38 : P (t 41) ≤ P (t 38) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 38 ≤ 41))
  have hsurplus45 : P (t 55) ≤ P (t 45) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 45 ≤ 55))
  have hcost : (471983740 / 959722983) * (max 0 (s - τ)) +
      (166824574 / 656520385) * (windowLev s (t 42)) +
      (91851234 / 358599845) * (windowLev s (t 43)) +
      (26710577 / 245951417) * (windowLev s (t 44)) +
      (369871670 / 970393771) * (windowLev s (t 45)) +
      (3445813126216969956108424673363128673305467989890697906846910515633193203130962323942610333718445895004661219347478653904003357536897898472973944510508595191523729734019 / 311258185501622262401208435261871314316266275427078150597401868730044953495310127719246707566304850387572527336523125400747207135942982468289662834685412505752992197600) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (471983740 / 959722983) * (max 0 (s - τ)) +
        (166824574 / 656520385) * (windowLev s (t 42)) +
        (91851234 / 358599845) * (windowLev s (t 43)) +
        (26710577 / 245951417) * (windowLev s (t 44)) +
        (369871670 / 970393771) * (windowLev s (t 45)) +
        (3445813126216969956108424673363128673305467989890697906846910515633193203130962323942610333718445895004661219347478653904003357536897898472973944510508595191523729734019 / 311258185501622262401208435261871314316266275427078150597401868730044953495310127719246707566304850387572527336523125400747207135942982468289662834685412505752992197600) * a ≤
        (471983740 / 959722983) * (rectangleMix θ η (1 / 3840) 0 (61 / 8960) (1 / 224)) +
        (166824574 / 656520385) * (rectangleMix θ η (931 / 124800) (547 / 78000) (931 / 124800) (547 / 78000)) +
        (91851234 / 358599845) * (rectangleMix θ η (3729 / 582400) (2173 / 364000) (3729 / 582400) (2173 / 364000)) +
        (26710577 / 245951417) * (rectangleMix θ η (1823 / 336000) (1051 / 210000) (1823 / 336000) (1051 / 210000)) +
        (369871670 / 970393771) * (rectangleMix θ η (139 / 30720) (53 / 12800) (139 / 30720) (53 / 12800)) +
        (3445813126216969956108424673363128673305467989890697906846910515633193203130962323942610333718445895004661219347478653904003357536897898472973944510508595191523729734019 / 311258185501622262401208435261871314316266275427078150597401868730044953495310127719246707566304850387572527336523125400747207135942982468289662834685412505752992197600) * a := by
          linarith only [hc0, hc25, hc26, hc27, hc28]
      _ = rectangleMix θ η (3461154472353452068255344250024309446884422624069691630144754131276152873523027487808909625520840574410856314473175920777259148691727212419806608594949764686893504160444967656042286839057 / 42164016459818177378176334102118091829040295551861901289720662027969792203082512660424051198300228195239316893637187308491480116412257584579719730254330008986239468516427559018568910080000) (894554142436008614527292918251623191362346679599815436867678043704442639046689198372908713843199594759711935729379098452247094896704416341172899610800842732383238384536680412251 / 10787250156554884065323577444670595614860282773278821502497096507121260836494058058998980065521457010828118440646045060226320305370207871371089065659604537148150189041522898200000) (171282157951061348896499347007526190532692322848765900147262576344670174070142888639108051078783217613494587468600870340166808863627102554222112212563481767774805417552014323669410824717 / 2007810307610389398960777814386575801382871216755328632843841048950942485861072031448764342776201342630443661601770824213880005543440837360939034774015714713630450881734645667550900480000) (2056258549591183419849290645233554296238850231534813088700443085285433445211863549660423535921239354416548156738058145032593617258883358369139909938836315092878920858600388003923249459377 / 24156467763437497456246858079338490110387669326587547613902462620191026783016022878367945999026172403522525303646305228823243816694522574498797762124876567648366362170869955687721771400000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (471983740 / 959722983) * hr0 +
    (487739243 / 959722983) * hr1 +
    (75568069519726491 / 1273885682465443210776509470361230) * hr2 +
    (112000136910535901073755671 / 1932568092372729774513349743942210708726660) * hr3 +
    (98059597 / 839483863) * hr4 +
    (17495627 / 569368922) * hr5 +
    (31966501713263516599527450093921395241048198310561187 / 294830914407295548904055645034217995284147857209814157660485268712660) * hr6 +
    (69426550 / 996583397) * hr7 +
    (84952416 / 782243195) * hr8 +
    (176372564455590359451462817093766963440343609 / 559200310146332617936749660524456246891828672632358167869240) * hr9 +
    (54548375044209951347350689 / 282706362244309293487468753284432680065288) * hr10 +
    (54548375044209951347350689 / 282706362244309293487468753284432680065288) * hr11 +
    (54548375044209951347350689 / 282706362244309293487468753284432680065288) * hr12 +
    (54548375044209951347350689 / 282706362244309293487468753284432680065288) * hr13 +
    (54548375044209951347350689 / 282706362244309293487468753284432680065288) * hr14 +
    (54548375044209951347350689 / 282706362244309293487468753284432680065288) * hr15 +
    (19087803 / 490229506) * hr16 +
    (4272736714706343698004466389015040660653483203054213 / 15868819107165623786212931036791276543986092045338944566310497275140) * hr17 +
    (67919437 / 872182934) * hr18 +
    (2718479579962475976039637026111636703800553593968131 / 26666411308730757213704314194446137499008089261583014278827732645200) * hr19 +
    (8109339 / 791718800) * hr20 +
    (112000136910535901073755671 / 1932568092372729774513349743942210708726660) * hr21 +
    (75568069519726491 / 1273885682465443210776509470361230) * hr22 +
    (75568069519726491 / 1273885682465443210776509470361230) * hr23 +
    (6469735408691937 / 3697014140057007126369973440732530) * hr24 +
    (166824574 / 656520385) * hr25 +
    (91851234 / 358599845) * hr26 +
    (26710577 / 245951417) * hr27 +
    (369871670 / 970393771) * hr28 +
    (121679255 / 319237186) * hr29 +
    (72040772 / 567017607) * hr30 +
    (166824574 / 656520385) * hr31 +
    (72040772 / 567017607) * hr32 +
    (53109435 / 978065041) * hr33 +
    (121679255 / 319237186) * hr34 +
    (46018517 / 423739235) * hr35 +
    (91851234 / 358599845) * hr36 +
    (89268415 / 702612724) * hr37 +
    (126513160 / 995758197) * hr38 +
    (98059597 / 839483863) * hr39 +
    (147298966 / 998383285) * hr40 +
    (25519749 / 172971281) * hr41 +
    (98059597 / 839483863) * hr42 +
    (107160327 / 986733992) * hr43 +
    (126513160 / 995758197) * hr44 +
    (126513160 / 995758197) * hr45 +
    (98059597 / 839483863) * hr46 +
    (108277441 / 733897801) * hr47 +
    (44733841 / 411909918) * hr48 +
    (524479750218327318 / 11237912280088326866570087071003955) * hRemainder +
    (3198406135 / 57907479117635217406623222) * hCutoff +
    (19706392417490715003656299 / 3393846144253504375284116518551614231470860) * hsurplus2 +
    (5394239297529543523577317932722891 / 712817440443003097388701539192759143350444481706564) * hsurplus6 +
    (23551829264740296649776670772571946965093817793191 / 5014389222271897604632063820113233620123752498797685093652966706732) * hsurplus7 +
    (336722414429780501350840513034578655414818898513561 / 32404926585822244999032418032728884202438678614946786582014635754668) * hsurplus9 +
    (9191384359256077907233802646840043 / 66522919216084511751135441767357592860190518549480) * hsurplus11 +
    (192948338111803272917337103309465 / 6985725946321173350676061100440182575593718427704) * hsurplus16 +
    (259456307596553162049458853 / 560445291276519074558246614387147886742298) * hsurplus20 +
    (16021334101066426 / 859521505906454959202830685347767) * hsurplus21 +
    (192948338111803272917337103309465 / 6985725946321173350676061100440182575593718427704) * hsurplus26 +
    (9191384359256077907233802646840043 / 66522919216084511751135441767357592860190518549480) * hsurplus27 +
    (584586180215893995595677630341973272686799 / 35054887109133812561756462124829869451186058547767003687640) * hsurplus32 +
    (1712929411981692107673184372833606117075457 / 254721181577623866929481831061690862682948676721924054441940) * hsurplus33 +
    (30193777196445802773324998039187197940707 / 9248623880940033355498207950899329264646268438859354853340) * hsurplus35 +
    (602967049772467508818527135140888447679979 / 92776972713057538547116137294879396826584953810447296798800) * hsurplus37 +
    (19706392417490715003656299 / 3393846144253504375284116518551614231470860) * hsurplus38 +
    (524479750218327318 / 11237912280088326866570087071003955) * hsurplus45 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell041 : Range (7 / 1000) (57 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (75 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1 / 224) (19 / 8960) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-75 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-75 / 4)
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
  have hr7 : P (t 5) - P (t 6) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 5)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 6) - P (t 7) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 6)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 10) - P (t 11) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 10)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 11) - P (t 12) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 11)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 12) - P (t 13) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 12)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 13) - P (t 14) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 13)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr13 : P (t 16) - P (t 17) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 16)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr15 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr16 : P (t 18) - P (t 19) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 18)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 26) - P (t 27) ≤ P (t 25) - P (t 26) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 25
  have hr18 : P (t 26) - P (t 27) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 26)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr19 : P (t 27) - P (t 28) ≤ P (t 26) - P (t 27) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 26
  have hr20 : P (t 29) - P (t 30) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 29)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr21 : P (t 30) - P (t 31) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 30)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 31) - P (t 32) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 31)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr23 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr25 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr26 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr27 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr28 : P (t 37) - P (t 38) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 37)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr29 : P (t 38) - P (t 39) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 38)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr30 : P (t 39) - P (t 40) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 39)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr31 : P (t 40) - P (t 41) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 40)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr32 : P (t 41) - P (t 42) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 41)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr33 : P (t 42) - P (t 43) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 42)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr34 : P (t 43) - P (t 44) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 43)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr35 : P (t 44) - P (t 45) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 44)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr36 : P (t 45) - P (t 46) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 45)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr37 : P (t 46) - P (t 47) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 46)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr38 : P (t 47) - P (t 48) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 47)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr39 : P (t 48) - P (t 49) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 48)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr40 : P (t 49) - P (t 50) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 49)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr41 : P (t 50) - P (t 51) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 50)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr42 : P (t 51) - P (t 52) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 51)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr43 : P (t 52) - P (t 53) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 52)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr44 : P (t 53) - P (t 54) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 53)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr45 : P (t 54) - P (t 55) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 54)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc46 : windowLev s (t 43) ≤ rectangleMix θ η (2173 / 364000) (16123 / 2912000) (2173 / 364000) (16123 / 2912000) := by
    have he : t 43 = (1 / 4) + 0 * s + (-97 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-97 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨321, 3999⟩) (B := ⟨2173, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2471, 31999⟩) (B := ⟨16123, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨321, 3999⟩) (B := ⟨2173, 363999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2471, 31999⟩) (B := ⟨16123, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr46 : P (t 43) ≤ windowLev s (t 43) := by
    exact profile_le_windowLev (t := t 43) hP h420 hs₁ hs₂ ha.le hex
  have hc47 : windowLev s (t 44) ≤ rectangleMix θ η (1051 / 210000) (3529 / 768000) (1051 / 210000) (3529 / 768000) := by
    have he : t 44 = (1 / 4) + 0 * s + (-101 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-101 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨293, 3999⟩) (B := ⟨1051, 209999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2243, 31999⟩) (B := ⟨3529, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨293, 3999⟩) (B := ⟨1051, 209999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2243, 31999⟩) (B := ⟨3529, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr47 : P (t 44) ≤ windowLev s (t 44) := by
    exact profile_le_windowLev (t := t 44) hP h420 hs₁ hs₂ ha.le hex
  have hc48 : windowLev s (t 45) ≤ rectangleMix θ η (53 / 12800) (403 / 102400) (53 / 12800) (403 / 102400) := by
    have he : t 45 = (1 / 4) + 0 * s + (-105 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-105 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨53, 799⟩) (B := ⟨53, 12799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨403, 6399⟩) (B := ⟨403, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨53, 799⟩) (B := ⟨53, 12799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨403, 6399⟩) (B := ⟨403, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr48 : P (t 45) ≤ windowLev s (t 45) := by
    exact profile_le_windowLev (t := t 45) hP h420 hs₁ hs₂ ha.le hex
  have hc49 : windowLev s (t 55) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 55 = (1 / 4) + 0 * s + (-145 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-145 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr49 : P (t 55) ≤ windowLev s (t 55) := by
    exact profile_le_windowLev (t := t 55) hP h420 hs₁ hs₂ ha.le hex
  have hr50 : (P (t 38) - P (t 39)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 38)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 38) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr51 : (P (t 39) - P (t 40)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 39)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 39) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr52 : (P (t 0) - P (t 5)) + (P (t 40) - P (t 45)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr53 : (P (t 0) - P (t 7)) + (P (t 37) - P (t 44)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 0 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr54 : (P (t 9) - P (t 16)) + (P (t 28) - P (t 35)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr55 : (P (t 18) - P (t 25)) + (P (t 19) - P (t 26)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 18 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr56 : (P (t 0) - P (t 9)) + (P (t 34) - P (t 43)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr57 : (P (t 5) - P (t 14)) + (P (t 29) - P (t 38)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 5 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr58 : (P (t 7) - P (t 16)) + (P (t 27) - P (t 36)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 7 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr59 : (P (t 9) - P (t 18)) + (P (t 25) - P (t 34)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr60 : (P (t 10) - P (t 19)) + (P (t 24) - P (t 33)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 10 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr61 : (P (t 16) - P (t 25)) + (P (t 18) - P (t 27)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 16 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr62 : (P (t 0) - P (t 10)) + (P (t 33) - P (t 43)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr63 : (P (t 14) - P (t 24)) + (P (t 19) - P (t 29)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 14 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hsurplus7 : P (t 9) ≤ P (t 7) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 7 ≤ 9))
  have hsurplus9 : P (t 10) ≤ P (t 9) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 9 ≤ 10))
  have hsurplus14 : P (t 16) ≤ P (t 14) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 14 ≤ 16))
  have hsurplus17 : P (t 18) ≤ P (t 17) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 17 ≤ 18))
  have hsurplus19 : P (t 25) ≤ P (t 19) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 19 ≤ 25))
  have hsurplus25 : P (t 26) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 26))
  have hsurplus27 : P (t 28) ≤ P (t 27) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 27 ≤ 28))
  have hsurplus28 : P (t 29) ≤ P (t 28) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 28 ≤ 29))
  have hsurplus33 : P (t 34) ≤ P (t 33) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 33 ≤ 34))
  have hsurplus35 : P (t 36) ≤ P (t 35) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 35 ≤ 36))
  have hcost : (363744617 / 485521229) * (max 0 (s - τ)) +
      (593553141 / 803862286) * (windowLev s (t 43)) +
      (76188160 / 559321899) * (windowLev s (t 44)) +
      (57087096 / 455210513) * (windowLev s (t 45)) +
      (332746291 / 204670740442493221524511482) * (windowLev s (t 55)) +
      (30222590526408488888957104442930825016985324164491157969135776152416108079220029012036908705064312720528881131671603 / 2767862408255037772583895220054264197298147158850542794088080957964033004811008555442994868621999136747339731372800) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (363744617 / 485521229) * (max 0 (s - τ)) +
        (593553141 / 803862286) * (windowLev s (t 43)) +
        (76188160 / 559321899) * (windowLev s (t 44)) +
        (57087096 / 455210513) * (windowLev s (t 45)) +
        (332746291 / 204670740442493221524511482) * (windowLev s (t 55)) +
        (30222590526408488888957104442930825016985324164491157969135776152416108079220029012036908705064312720528881131671603 / 2767862408255037772583895220054264197298147158850542794088080957964033004811008555442994868621999136747339731372800) * a ≤
        (363744617 / 485521229) * (rectangleMix θ η 0 0 (1 / 224) (19 / 8960)) +
        (593553141 / 803862286) * (rectangleMix θ η (2173 / 364000) (16123 / 2912000) (2173 / 364000) (16123 / 2912000)) +
        (76188160 / 559321899) * (rectangleMix θ η (1051 / 210000) (3529 / 768000) (1051 / 210000) (3529 / 768000)) +
        (57087096 / 455210513) * (rectangleMix θ η (53 / 12800) (403 / 102400) (53 / 12800) (403 / 102400)) +
        (332746291 / 204670740442493221524511482) * (rectangleMix θ η 0 0 0 0) +
        (30222590526408488888957104442930825016985324164491157969135776152416108079220029012036908705064312720528881131671603 / 2767862408255037772583895220054264197298147158850542794088080957964033004811008555442994868621999136747339731372800) * a := by
          linarith only [hc0, hc46, hc47, hc48, hc49]
      _ = rectangleMix θ η (4768741013187523800345569795598086708157395849943724367984982333913329530016583238317707607834944307337826285738346441 / 58125110573355793224261799621139548143261090335861398675849700117244693101031179664302892241061981871694134358828800000) (2031474279180239906443385176029454277030267110287278779593235628946644954546491147047984738835977670269829242362565389 / 24473730767728755041794441945742967639267827509836378389831452680945133937276286174443323048868202893344898677401600000) (4963144533465822940557262925907656752531107012074313882500901460242539744075203370839117288400350077506495055540946441 / 58125110573355793224261799621139548143261090335861398675849700117244693101031179664302892241061981871694134358828800000) (295764997605128533497960543155909755129287048959056668928059922030355285336887881936038096421294117757651856617583627 / 3496247252532679291684920277963281091323975358548054055690207525849304848182326596349046149838314699049271239628800000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (363744617 / 485521229) * hr0 +
    (121776612 / 485521229) * hr1 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr2 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr3 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr4 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr5 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr6 +
    (74592549238159509 / 1335130277806357277546592065329280) * hr7 +
    (74592549238159509 / 1335130277806357277546592065329280) * hr8 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr9 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr10 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr11 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr12 +
    (245909205418030425 / 4300009333561089572824827872320084) * hr13 +
    (946179 / 27784823) * hr14 +
    (63764373 / 936229729) * hr15 +
    (8316912080115212269 / 185614934556176057590224658770493975) * hr16 +
    (63640913 / 622944673) * hr17 +
    (48278935001403199087061381 / 858921613780186821491716699123663626088274) * hr18 +
    (126212187 / 926564444) * hr19 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr20 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr21 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr22 +
    (2249856760028900460016009549 / 83208499189762158603916180276076897760653300) * hr23 +
    (31881313670925130959262512997573 / 355038386086695781310675900830229399484035305600) * hr24 +
    (3784716 / 27784823) * hr25 +
    (127528746 / 936229729) * hr26 +
    (74592549238159509 / 1335130277806357277546592065329280) * hr27 +
    (74592549238159509 / 1335130277806357277546592065329280) * hr28 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr29 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr30 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr31 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr32 +
    (18162267377857761 / 21942795728551157025805918980245120) * hr33 +
    (744727757 / 365403165360532337045387126) * hr34 +
    (6281186371 / 218298977290929378730649106) * hr35 +
    (332746291 / 204670740442493221524511482) * hr36 +
    (332746291 / 204670740442493221524511482) * hr37 +
    (332746291 / 204670740442493221524511482) * hr38 +
    (332746291 / 204670740442493221524511482) * hr39 +
    (332746291 / 204670740442493221524511482) * hr40 +
    (332746291 / 204670740442493221524511482) * hr41 +
    (332746291 / 204670740442493221524511482) * hr42 +
    (332746291 / 204670740442493221524511482) * hr43 +
    (332746291 / 204670740442493221524511482) * hr44 +
    (332746291 / 204670740442493221524511482) * hr45 +
    (593553141 / 803862286) * hr46 +
    (76188160 / 559321899) * hr47 +
    (57087096 / 455210513) * hr48 +
    (332746291 / 204670740442493221524511482) * hr49 +
    (60888306 / 485521229) * hr50 +
    (60888306 / 485521229) * hr51 +
    (60888306 / 485521229) * hr52 +
    (127528746 / 936229729) * hr53 +
    (108111326 / 793680175) * hr54 +
    (54055663 / 793680175) * hr55 +
    (348605753 / 568717215) * hr56 +
    (70391331 / 561298019) * hr57 +
    (84580311 / 620931391) * hr58 +
    (295372809 / 619550636) * hr59 +
    (60888306 / 485521229) * hr60 +
    (157683014 / 514489757) * hr61 +
    (95801677 / 763919232) * hr62 +
    (60888306 / 485521229) * hr63 +
    (794137475824629 / 885492390259824630061473382709120) * hsurplus7 +
    (2733073209894312517013838877 / 32730068738619321248755242702721352947401600) * hsurplus9 +
    (4151192445843119629 / 148242994582459338064965057851160700) * hsurplus14 +
    (234055744044630649201926699 / 4025796573057369495710514363373878844577236) * hsurplus17 +
    (4990724103 / 198257894197008624995526775) * hsurplus19 +
    (995934812437391894225956867 / 76516795307309971796717147678864241107299700) * hsurplus25 +
    (23430518532292390 / 10816438738389762029048128919442311) * hsurplus27 +
    (4151192445843119629 / 148242994582459338064965057851160700) * hsurplus28 +
    (2733073209894312517013838877 / 32730068738619321248755242702721352947401600) * hsurplus33 +
    (484873838336062814031719995302633 / 2094026677625811693242415708828285560281073632640) * hsurplus35 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell042 : Range (57 / 8000) (29 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (73 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1273 / 224000) (381 / 112000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-73 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-73 / 4)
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
  have hr7 : P (t 5) - P (t 6) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 5)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 6) - P (t 7) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 6)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 7) - P (t 8) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 7)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr11 : P (t 8) - P (t 9) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 8)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr13 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr14 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr15 : P (t 11) - P (t 12) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 11)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr16 : P (t 12) - P (t 13) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 12)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 13) - P (t 14) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 13)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 14) - P (t 15) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 14)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr19 : P (t 15) - P (t 16) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 15)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 17) - P (t 18) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 17)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr21 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr22 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr23 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr25 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr26 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr27 : P (t 26) - P (t 27) ≤ P (t 25) - P (t 26) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 25
  have hr28 : P (t 26) - P (t 27) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 26)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr29 : P (t 27) - P (t 28) ≤ P (t 26) - P (t 27) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 26
  have hr30 : P (t 28) - P (t 29) ≤ P (t 27) - P (t 28) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hr31 : P (t 28) - P (t 29) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 28)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr32 : P (t 29) - P (t 30) ≤ P (t 28) - P (t 29) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 28
  have hr33 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr34 : P (t 31) - P (t 32) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 31)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr35 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr36 : P (t 33) - P (t 34) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 33)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr37 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr38 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr39 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr40 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr41 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr42 : P (t 37) - P (t 38) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 37)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr43 : P (t 38) - P (t 39) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 38)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr44 : P (t 39) - P (t 40) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 39)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr45 : P (t 40) - P (t 41) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 40)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr46 : P (t 41) - P (t 42) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 41)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr47 : P (t 43) - P (t 44) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 43)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr48 : P (t 44) - P (t 45) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 44)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr49 : P (t 45) - P (t 46) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 45)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr50 : P (t 46) - P (t 47) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 46)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr51 : P (t 47) - P (t 48) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 47)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr52 : P (t 48) - P (t 49) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 48)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr53 : P (t 49) - P (t 50) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 49)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr54 : P (t 50) - P (t 51) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 50)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr55 : P (t 51) - P (t 52) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 51)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr56 : P (t 52) - P (t 53) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 52)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr57 : P (t 53) - P (t 54) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 53)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc58 : windowLev s (t 42) ≤ rectangleMix θ η (503 / 83200) (1637 / 291200) (503 / 83200) (1637 / 291200) := by
    have he : t 42 = (1 / 4) + 0 * s + (-95 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-95 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨517, 6399⟩) (B := ⟨503, 83199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨249, 3199⟩) (B := ⟨1637, 291199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨517, 6399⟩) (B := ⟨503, 83199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨249, 3199⟩) (B := ⟨1637, 291199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr58 : P (t 42) ≤ windowLev s (t 42) := by
    exact profile_le_windowLev (t := t 42) hP h420 hs₁ hs₂ ha.le hex
  have hc59 : windowLev s (t 43) ≤ rectangleMix θ η (2833 / 560000) (1787 / 384000) (2833 / 560000) (1787 / 384000) := by
    have he : t 43 = (1 / 4) + 0 * s + (-99 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-99 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2357, 31999⟩) (B := ⟨2833, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1129, 15999⟩) (B := ⟨1787, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2357, 31999⟩) (B := ⟨2833, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1129, 15999⟩) (B := ⟨1787, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr59 : P (t 43) ≤ windowLev s (t 43) := by
    exact profile_le_windowLev (t := t 43) hP h420 hs₁ hs₂ ha.le hex
  have hc60 : windowLev s (t 44) ≤ rectangleMix θ η (2129 / 512000) (1013 / 256000) (2129 / 512000) (1013 / 256000) := by
    have he : t 44 = (1 / 4) + 0 * s + (-103 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-103 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2129, 31999⟩) (B := ⟨2129, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1013, 15999⟩) (B := ⟨1013, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2129, 31999⟩) (B := ⟨2129, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1013, 15999⟩) (B := ⟨1013, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr60 : P (t 44) ≤ windowLev s (t 44) := by
    exact profile_le_windowLev (t := t 44) hP h420 hs₁ hs₂ ha.le hex
  have hc61 : windowLev s (t 54) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 54 = (1 / 4) + 0 * s + (-143 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-143 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr61 : P (t 54) ≤ windowLev s (t 54) := by
    exact profile_le_windowLev (t := t 54) hP h420 hs₁ hs₂ ha.le hex
  have hr62 : (P (t 37) - P (t 38)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 37)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 37) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr63 : (P (t 38) - P (t 39)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 38)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 38) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr64 : (P (t 31) - P (t 32)) + (P (t 5) - P (t 6)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 31)) (v := (t 5))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 31) + windowMass P a (t 5) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr65 : (P (t 0) - P (t 5)) + (P (t 39) - P (t 44)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr66 : (P (t 0) - P (t 7)) + (P (t 36) - P (t 43)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 0 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr67 : (P (t 0) - P (t 9)) + (P (t 33) - P (t 42)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr68 : (P (t 6) - P (t 15)) + (P (t 27) - P (t 36)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 6 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr69 : (P (t 7) - P (t 16)) + (P (t 26) - P (t 35)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 7 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr70 : (P (t 8) - P (t 17)) + (P (t 25) - P (t 34)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 8 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr71 : (P (t 9) - P (t 18)) + (P (t 24) - P (t 33)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr72 : (P (t 15) - P (t 24)) + (P (t 18) - P (t 27)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 15 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr73 : (P (t 16) - P (t 25)) + (P (t 17) - P (t 26)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 16 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr74 : (P (t 0) - P (t 10)) + (P (t 32) - P (t 42)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr75 : (P (t 10) - P (t 20)) + (P (t 22) - P (t 32)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 22 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr76 : (P (t 11) - P (t 21)) + (P (t 21) - P (t 31)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 11 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr77 : (P (t 12) - P (t 22)) + (P (t 20) - P (t 30)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 12 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hsurplus9 : P (t 10) ≤ P (t 9) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 9 ≤ 10))
  have hsurplus10 : P (t 11) ≤ P (t 10) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 10 ≤ 11))
  have hsurplus16 : P (t 17) ≤ P (t 16) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 16 ≤ 17))
  have hsurplus18 : P (t 19) ≤ P (t 18) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 18 ≤ 19))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus21 : P (t 22) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 22))
  have hsurplus22 : P (t 24) ≤ P (t 22) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 22 ≤ 24))
  have hsurplus24 : P (t 25) ≤ P (t 24) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 24 ≤ 25))
  have hsurplus25 : P (t 26) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 26))
  have hsurplus27 : P (t 28) ≤ P (t 27) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 27 ≤ 28))
  have hsurplus29 : P (t 30) ≤ P (t 29) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 29 ≤ 30))
  have hsurplus30 : P (t 31) ≤ P (t 30) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 30 ≤ 31))
  have hsurplus35 : P (t 36) ≤ P (t 35) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 35 ≤ 36))
  have hsurplus42 : P (t 43) ≤ P (t 42) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 42 ≤ 43))
  have hcost : (165953117 / 281783179) * (max 0 (s - τ)) +
      (654691423 / 890329207) * (windowLev s (t 42)) +
      (53160205 / 898991129) * (windowLev s (t 43)) +
      (57915031 / 281783179) * (windowLev s (t 44)) +
      (103207686 / 225538709525547858911690837) * (windowLev s (t 54)) +
      (105648773588077519023073167232942802439430003864688065337738403309419273026475288011207320195829817530597239417634345921005385371517178306179956722645441239732084708258704181 / 9831939590130124923068953329573766607814236824911960540057268829587013697993659120628061371184261292628359760878576488873160448903369127480828421077464045211865867903175360) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (165953117 / 281783179) * (max 0 (s - τ)) +
        (654691423 / 890329207) * (windowLev s (t 42)) +
        (53160205 / 898991129) * (windowLev s (t 43)) +
        (57915031 / 281783179) * (windowLev s (t 44)) +
        (103207686 / 225538709525547858911690837) * (windowLev s (t 54)) +
        (105648773588077519023073167232942802439430003864688065337738403309419273026475288011207320195829817530597239417634345921005385371517178306179956722645441239732084708258704181 / 9831939590130124923068953329573766607814236824911960540057268829587013697993659120628061371184261292628359760878576488873160448903369127480828421077464045211865867903175360) * a ≤
        (165953117 / 281783179) * (rectangleMix θ η 0 0 (1273 / 224000) (381 / 112000)) +
        (654691423 / 890329207) * (rectangleMix θ η (503 / 83200) (1637 / 291200) (503 / 83200) (1637 / 291200)) +
        (53160205 / 898991129) * (rectangleMix θ η (2833 / 560000) (1787 / 384000) (2833 / 560000) (1787 / 384000)) +
        (57915031 / 281783179) * (rectangleMix θ η (2129 / 512000) (1013 / 256000) (2129 / 512000) (1013 / 256000)) +
        (103207686 / 225538709525547858911690837) * (rectangleMix θ η 0 0 0 0) +
        (105648773588077519023073167232942802439430003864688065337738403309419273026475288011207320195829817530597239417634345921005385371517178306179956722645441239732084708258704181 / 9831939590130124923068953329573766607814236824911960540057268829587013697993659120628061371184261292628359760878576488873160448903369127480828421077464045211865867903175360) * a := by
          linarith only [hc0, hc58, hc59, hc60, hc61]
      _ = rectangleMix θ η (28343873235762820778889948594923453219942309603560988658243682322870189163232340067473663663322019871766805522554660865686386854274310612151796839966735572878553950106024529 / 344980336495793856949787836125395319572429362277612650528325222090772410455917863881686363901202150618538938978195666276251243821170846578274681441314527902170732207128960000) (394557718845444917178868747405560660665314144050135616945509009841797760184323005090388634891618029735702034140532704068829505375445675369201119805289127854831112210875067291 / 4746453595235232721481563676345956293427562605129911984855233228076489371445214747889408937813091658510242643182761063593939527056798889128675789485672297688486970711877760000) (206489564319103744007912251452081296631501417004959009263687598922701118649998222304837129549888917886426581387075003806904967911152800139092140601105959464452570019832097323 / 2414862355470556998648514852877767237007005535943288553698276554635406873191425047171804547308415054329772572847369663933758706748195926047922770089201695315195125449902720000) (404066974900408633441498932379051523081215019499005073799638936041862603336073921420365017913011289797646832431286062550492497759798625807858649594779874483001958714086374531 / 4746453595235232721481563676345956293427562605129911984855233228076489371445214747889408937813091658510242643182761063593939527056798889128675789485672297688486970711877760000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (165953117 / 281783179) * hr0 +
    (115830062 / 281783179) * hr1 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr2 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr3 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr4 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr5 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr6 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr7 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr8 +
    (544978319118546106103813057 / 9666679921745049812360354079270068570674152) * hr9 +
    (83608739 / 947716886) * hr10 +
    (424030572525296033889102745209013302777083 / 6946260822403619165435369591811891446749663800006199569528) * hr11 +
    (53856636 / 203490863) * hr12 +
    (226314823 / 855103513) * hr13 +
    (35733035 / 604280617) * hr14 +
    (963597446610459700611534834768664878162649 / 2071950694385790877343448770724764279466712660178558840928) * hr15 +
    (3577172658571695330469046603381747883769583 / 27279997938644828974597653868560307175108480189318967953568) * hr16 +
    (3577172658571695330469046603381747883769583 / 27279997938644828974597653868560307175108480189318967953568) * hr17 +
    (3577172658571695330469046603381747883769583 / 27279997938644828974597653868560307175108480189318967953568) * hr18 +
    (9320436630084166053070425471981695901678745 / 89419630849881533002952837538289184257752987157818821998176) * hr19 +
    (122226382046896518476712257777440281570440407 / 269389567994643055761509437584615335125207413437050917199776) * hr20 +
    (39931207 / 675275817) * hr21 +
    (31901014 / 539477389) * hr22 +
    (2761326898213175595068215875474248883678289499 / 10027440968780287236739843699632046524309387242072004921314968) * hr23 +
    (37319577 / 631110596) * hr24 +
    (25286515 / 855239466) * hr25 +
    (8713585 / 147355256) * hr26 +
    (1220391 / 20638007) * hr27 +
    (203684063275837311714610000905348390620594217475629580031855 / 524321263749279840393379441652824739432922813103376812966654117930852161696) * hr28 +
    (50402182 / 852350259) * hr29 +
    (24236972 / 409870933) * hr30 +
    (831409402978675827264885856878149226025479348772224820586513 / 1451477895531160461384408343399976497470076563897930914747600409527794623840) * hr31 +
    (15352539 / 259626470) * hr32 +
    (58432375 / 988148687) * hr33 +
    (13999447527246024158630593 / 107234018703962148615097877333804123265888) * hr34 +
    (563539172146477795530271 / 84117747289046174078081800236787519004448) * hr35 +
    (3125413456135051652702100024113569 / 50934087867551154700221125416884341305100630688840) * hr36 +
    (124753872 / 707051395) * hr37 +
    (164540902075163112950118592997043931 / 2935111558499437498982515017166153029352887952439640) * hr38 +
    (53856636 / 203490863) * hr39 +
    (57915031 / 281783179) * hr40 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr41 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr42 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr43 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr44 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr45 +
    (115451470326772031 / 1832801330052397750398091056013176) * hr46 +
    (103207686 / 225538709525547858911690837) * hr47 +
    (103207686 / 225538709525547858911690837) * hr48 +
    (103207686 / 225538709525547858911690837) * hr49 +
    (103207686 / 225538709525547858911690837) * hr50 +
    (103207686 / 225538709525547858911690837) * hr51 +
    (103207686 / 225538709525547858911690837) * hr52 +
    (103207686 / 225538709525547858911690837) * hr53 +
    (103207686 / 225538709525547858911690837) * hr54 +
    (103207686 / 225538709525547858911690837) * hr55 +
    (103207686 / 225538709525547858911690837) * hr56 +
    (103207686 / 225538709525547858911690837) * hr57 +
    (654691423 / 890329207) * hr58 +
    (53160205 / 898991129) * hr59 +
    (57915031 / 281783179) * hr60 +
    (103207686 / 225538709525547858911690837) * hr61 +
    (57915031 / 281783179) * hr62 +
    (57915031 / 281783179) * hr63 +
    (57915031 / 281783179) * hr64 +
    (57915031 / 281783179) * hr65 +
    (1220391 / 20638007) * hr66 +
    (296776255 / 672800168) * hr67 +
    (57915031 / 281783179) * hr68 +
    (33848871 / 229710623) * hr69 +
    (2803783 / 31781277) * hr70 +
    (207926807 / 785626592) * hr71 +
    (189836550 / 923641853) * hr72 +
    (139181090 / 944532977) * hr73 +
    (275653679 / 936863838) * hr74 +
    (47082705 / 530809768) * hr75 +
    (88939529 / 607521667) * hr76 +
    (49523487 / 837490666) * hr77 +
    (136379831015044984035992052372418141895333 / 1330633805271778809902442198310970267938285941010632204192) * hsurplus9 +
    (9720669639140730907042559308891634910127 / 265120707737816542988152485459536179871963728853126405472) * hsurplus10 +
    (136221081269317077451511578342320876387512777 / 367679078250027838131816800786952002188758002240137500165024) * hsurplus16 +
    (411549190325050010127800008691777710210525543 / 1479884537977431412700455211546675829045327258825411496977336) * hsurplus18 +
    (3683836216886559555539138485444768081 / 59895706255740192106563759599891880292489104785166588) * hsurplus20 +
    (10970811847206372258872465855 / 189810491648725834755478450562702579921472606) * hsurplus21 +
    (5274075618735607123039977159 / 117807078650444433351444346316201953548666488) * hsurplus22 +
    (3967804775132289618090711725481199976303311 / 213094980030919163880043375951595312478464111677073402415584) * hsurplus24 +
    (5823176701287045199236107313058898241970375774794439804045 / 139769469875391130448954123230427625806060414223167348182331712943219529376) * hsurplus25 +
    (110847249672452459734746028049668857008464317095314368614581 / 3176788458662065702395599211073588164854768991744772055918705383904093228832) * hsurplus27 +
    (127658928034828134417691757184528445446673979169319530361277 / 3499335671794611933370052632647975287883893387495258258346781280719783433760) * hsurplus29 +
    (5638329374177822439606494310872691791203699 / 64374912434987291692605510240990167920032970926606242576352) * hsurplus30 +
    (3401923819 / 64132398891520338343024296) * hsurplus35 +
    (1113903290 / 5177658951025336970877371) * hsurplus42 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell043 : Range (29 / 4000) (59 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (71 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (23 / 48000) 0 (787 / 112000) (1077 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-71 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-71 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : windowMass P a s ≤ (1 / 2) * a := by
    have h := window_le_half (t := s) hP hy (by linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 0) - P (t 1) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 0)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 1) - P (t 2) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 1)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr5 : P (t 2) - P (t 3) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 2)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr6 : P (t 3) - P (t 4) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 3)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 4) - P (t 5) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 4)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 5) - P (t 6) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 5)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 6) - P (t 7) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 6)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 7) - P (t 8) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 7)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 8) - P (t 9) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 8)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 9) - P (t 10) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 9)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr13 : P (t 11) - P (t 12) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 11)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 12) - P (t 13) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 12)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr15 : P (t 13) - P (t 14) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 13)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr16 : P (t 20) - P (t 21) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 20)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 27) - P (t 28) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 27)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 28) - P (t 29) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 28)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr19 : P (t 29) - P (t 30) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 29)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 31) - P (t 32) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 31)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr21 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 33) - P (t 34) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 33)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr23 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 35) - P (t 36) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 35)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr25 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr26 : P (t 37) - P (t 38) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 37)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr27 : P (t 38) - P (t 39) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 38)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr28 : P (t 39) - P (t 40) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 39)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr29 : P (t 40) - P (t 41) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 40)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc30 : windowLev s (t 41) ≤ rectangleMix θ η (1277 / 208000) (16669 / 2912000) (1277 / 208000) (16669 / 2912000) := by
    have he : t 41 = (1 / 4) + 0 * s + (-93 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-93 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1303, 15999⟩) (B := ⟨1277, 207999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2513, 31999⟩) (B := ⟨16669, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1303, 15999⟩) (B := ⟨1277, 207999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2513, 31999⟩) (B := ⟨16669, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr30 : P (t 41) ≤ windowLev s (t 41) := by
    exact profile_le_windowLev (t := t 41) hP h420 hs₁ hs₂ ha.le hex
  have hc31 : windowLev s (t 43) ≤ rectangleMix θ η (1613 / 384000) (2041 / 512000) (1613 / 384000) (2041 / 512000) := by
    have he : t 43 = (1 / 4) + 0 * s + (-101 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-101 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1071, 15999⟩) (B := ⟨1613, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2041, 31999⟩) (B := ⟨2041, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1071, 15999⟩) (B := ⟨1613, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2041, 31999⟩) (B := ⟨2041, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr31 : P (t 43) ≤ windowLev s (t 43) := by
    exact profile_le_windowLev (t := t 43) hP h420 hs₁ hs₂ ha.le hex
  have hr32 : (P (t 36) - P (t 37)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 36)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 36) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 37) - P (t 38)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 37)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 37) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 40) - P (t 41)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 40)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 40) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr35 : (P (t 0) - P (t 1)) + (P (t 35) - P (t 36)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 0)) (v := (t 35))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 0) + windowMass P a (t 35) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 30) - P (t 31)) + (P (t 5) - P (t 6)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 30)) (v := (t 5))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 30) + windowMass P a (t 5) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr37 : (P (t 10) - P (t 11)) + (P (t 25) - P (t 26)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 10)) (v := (t 25))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 10) + windowMass P a (t 25) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr38 : (P (t 15) - P (t 16)) + (P (t 20) - P (t 21)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 15)) (v := (t 20))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 15) + windowMass P a (t 20) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr39 : (P (t 0) - P (t 5)) + (P (t 38) - P (t 43)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr40 : (P (t 0) - P (t 9)) + (P (t 32) - P (t 41)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr41 : (P (t 5) - P (t 14)) + (P (t 27) - P (t 36)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 5 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr42 : (P (t 6) - P (t 15)) + (P (t 26) - P (t 35)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 6 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr43 : (P (t 9) - P (t 18)) + (P (t 23) - P (t 32)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr44 : (P (t 14) - P (t 23)) + (P (t 18) - P (t 27)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 14 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr45 : (P (t 16) - P (t 25)) + (P (t 16) - P (t 25)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 16 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr46 : (P (t 0) - P (t 10)) + (P (t 31) - P (t 41)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr47 : (P (t 1) - P (t 11)) + (P (t 30) - P (t 40)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 1 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr48 : (P (t 10) - P (t 20)) + (P (t 21) - P (t 31)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr49 : (P (t 11) - P (t 21)) + (P (t 20) - P (t 30)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 11 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hsurplus10 : P (t 11) ≤ P (t 10) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 10 ≤ 11))
  have hsurplus14 : P (t 15) ≤ P (t 14) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 14 ≤ 15))
  have hsurplus15 : P (t 16) ≤ P (t 15) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 15 ≤ 16))
  have hsurplus16 : P (t 20) ≤ P (t 16) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 16 ≤ 20))
  have hsurplus21 : P (t 25) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 25))
  have hsurplus25 : P (t 26) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 26))
  have hsurplus26 : P (t 27) ≤ P (t 26) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 26 ≤ 27))
  have hsurplus30 : P (t 31) ≤ P (t 30) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 30 ≤ 31))
  have hcost : (188318813 / 398766970) * (max 0 (s - τ)) +
      (800323072 / 982190117) * (windowLev s (t 41)) +
      (181867045 / 982190117) * (windowLev s (t 43)) +
      (58590213543533723726050465126284406775425188776547098626661981527872090009278724038587897071374843488651 / 5567592115364062889957848816928303000885898059620635585262794878559027916078612794960632853768466688640) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (188318813 / 398766970) * (max 0 (s - τ)) +
        (800323072 / 982190117) * (windowLev s (t 41)) +
        (181867045 / 982190117) * (windowLev s (t 43)) +
        (58590213543533723726050465126284406775425188776547098626661981527872090009278724038587897071374843488651 / 5567592115364062889957848816928303000885898059620635585262794878559027916078612794960632853768466688640) * a ≤
        (188318813 / 398766970) * (rectangleMix θ η (23 / 48000) 0 (787 / 112000) (1077 / 224000)) +
        (800323072 / 982190117) * (rectangleMix θ η (1277 / 208000) (16669 / 2912000) (1277 / 208000) (16669 / 2912000)) +
        (181867045 / 982190117) * (rectangleMix θ η (1613 / 384000) (2041 / 512000) (1613 / 384000) (2041 / 512000)) +
        (58590213543533723726050465126284406775425188776547098626661981527872090009278724038587897071374843488651 / 5567592115364062889957848816928303000885898059620635585262794878559027916078612794960632853768466688640) * a := by
          linarith only [hc0, hc30, hc31]
      _ = rectangleMix θ η (1832887490463471691056760520409614156211657754383038960791775189133293730540411902185617501245600928643643 / 22270368461456251559831395267713212003543592238482542341051179514236111664314451179842531415073866754560000) (3697451416040225573741506855346239033465385179819971710614631883960383615570170311469720343869566546579299 / 44540736922912503119662790535426424007087184476965084682102359028472223328628902359685062830147733509120000) (13312252763831725416688771678362453719734579085377123644896184404352800514189954297907267961517335796419101 / 155892579230193760918819766873992484024805145669377796387358256599652781650201158258897719905517067281920000) (26590101870521563372868124625007693505813769710545390301771510623102773562498122337018165933446400260190021 / 311785158460387521837639533747984968049610291338755592774716513199305563300402316517795439811034134563840000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (188318813 / 398766970) * hr0 +
    (210448157 / 398766970) * hr1 +
    (7928481 / 58259058471630503117205260) * hr2 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr3 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr4 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr5 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr6 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr7 +
    (2596908506002663626407579311 / 17288603452229923962015632381513357222074404) * hr8 +
    (34511927471937133874336285 / 2275445777531152846631437486194713580098496) * hr9 +
    (34511927471937133874336285 / 2275445777531152846631437486194713580098496) * hr10 +
    (34511927471937133874336285 / 2275445777531152846631437486194713580098496) * hr11 +
    (106781809653794237232295505 / 1803388248465589019799380715464652715743936) * hr12 +
    (3386429991732353874337643 / 2606527294544483159853608727224719736088128) * hr13 +
    (3386429991732353874337643 / 2606527294544483159853608727224719736088128) * hr14 +
    (3386429991732353874337643 / 2606527294544483159853608727224719736088128) * hr15 +
    (40296070081368131 / 15690816997992846267405029188191420) * hr16 +
    (3386429991732353874337643 / 2606527294544483159853608727224719736088128) * hr17 +
    (3386429991732353874337643 / 2606527294544483159853608727224719736088128) * hr18 +
    (3386429991732353874337643 / 2606527294544483159853608727224719736088128) * hr19 +
    (106781809653794237232295505 / 1803388248465589019799380715464652715743936) * hr20 +
    (34511927471937133874336285 / 2275445777531152846631437486194713580098496) * hr21 +
    (34511927471937133874336285 / 2275445777531152846631437486194713580098496) * hr22 +
    (34511927471937133874336285 / 2275445777531152846631437486194713580098496) * hr23 +
    (204974946889299518 / 4744515775235430435712511360826009) * hr24 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr25 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr26 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr27 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr28 +
    (1407722272553672407 / 34818959652037683553835283049155636) * hr29 +
    (800323072 / 982190117) * hr30 +
    (181867045 / 982190117) * hr31 +
    (181867045 / 982190117) * hr32 +
    (181867045 / 982190117) * hr33 +
    (46830845 / 297494348) * hr34 +
    (46830845 / 297494348) * hr35 +
    (143404012 / 910978289) * hr36 +
    (155746065 / 989381551) * hr37 +
    (46830845 / 297494348) * hr38 +
    (181867045 / 982190117) * hr39 +
    (25723021 / 927048822) * hr40 +
    (14854260 / 535342417) * hr41 +
    (75496683 / 479594944) * hr42 +
    (3397766 / 122454317) * hr43 +
    (3397766 / 122454317) * hr44 +
    (43956779 / 558473515) * hr45 +
    (485627668 / 771241083) * hr46 +
    (46830845 / 297494348) * hr47 +
    (456887008 / 967462809) * hr48 +
    (242813834 / 771241083) * hr49 +
    (557888470411463051052034564710866203 / 2238191109383139714384590269130999672901468882145728) * hsurplus10 +
    (142218186511539333 / 4868897385623159316840773943800384) * hsurplus14 +
    (3546104321965735 / 3020193334679663250711148998739828) * hsurplus15 +
    (313785237087523463 / 5669680781962697774147230625756165) * hsurplus16 +
    (313785237087523463 / 5669680781962697774147230625756165) * hsurplus21 +
    (864927461523852120 / 10044303651057018787954581407258561) * hsurplus25 +
    (142218186511539333 / 4868897385623159316840773943800384) * hsurplus26 +
    (118115763356259405626245526446440773 / 2060826286097651786977805422348134727730879012361792) * hsurplus30 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell044 : Range (59 / 8000) (3 / 400) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (71 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1077 / 224000) (29 / 11200) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-71 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-71 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 41) ≤ rectangleMix θ η (16669 / 2912000) (149 / 28000) (16669 / 2912000) (149 / 28000) := by
    have he : t 41 = (1 / 4) + 0 * s + (-93 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-93 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2513, 31999⟩) (B := ⟨16669, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨121, 1599⟩) (B := ⟨149, 27999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2513, 31999⟩) (B := ⟨16669, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨121, 1599⟩) (B := ⟨149, 27999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 41) ≤ windowLev s (t 41) := by
    exact profile_le_windowLev (t := t 41) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 42) ≤ rectangleMix θ η (3631 / 768000) (167 / 38400) (3631 / 768000) (167 / 38400) := by
    have he : t 42 = (1 / 4) + 0 * s + (-97 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-97 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2277, 31999⟩) (B := ⟨3631, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨109, 1599⟩) (B := ⟨167, 38399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2277, 31999⟩) (B := ⟨3631, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨109, 1599⟩) (B := ⟨167, 38399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 42) ≤ windowLev s (t 42) := by
    exact profile_le_windowLev (t := t 42) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 41) - P (t 42)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 41)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 41) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 8)) + (P (t 33) - P (t 41)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 0 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr6 : (P (t 8) - P (t 16)) + (P (t 25) - P (t 33)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 8 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr7 : (P (t 9) - P (t 17)) + (P (t 24) - P (t 32)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 9 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr8 : (P (t 16) - P (t 24)) + (P (t 17) - P (t 25)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 16 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr9 : (P (t 0) - P (t 9)) + (P (t 32) - P (t 41)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (683804730 / 999859313) * (max 0 (s - τ)) +
      (683804730 / 999859313) * (windowLev s (t 41)) +
      (316054583 / 999859313) * (windowLev s (t 42)) +
      (41674964781 / 3999437252) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (683804730 / 999859313) * (max 0 (s - τ)) +
        (683804730 / 999859313) * (windowLev s (t 41)) +
        (316054583 / 999859313) * (windowLev s (t 42)) +
        (41674964781 / 3999437252) * a ≤
        (683804730 / 999859313) * (rectangleMix θ η 0 0 (1077 / 224000) (29 / 11200)) +
        (683804730 / 999859313) * (rectangleMix θ η (16669 / 2912000) (149 / 28000) (16669 / 2912000) (149 / 28000)) +
        (316054583 / 999859313) * (rectangleMix θ η (3631 / 768000) (167 / 38400) (3631 / 768000) (167 / 38400)) +
        (41674964781 / 3999437252) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (821151502607837 / 9982595380992000) (3193109191849 / 38394597619200) (853976474121197 / 9982595380992000) (3261098919289 / 38394597619200) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (683804730 / 999859313) * hr0 +
    (316054583 / 999859313) * hr1 +
    (683804730 / 999859313) * hr2 +
    (316054583 / 999859313) * hr3 +
    (316054583 / 999859313) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 +
    (1 / 2) * hr9 + hcost

theorem windowBatch08 : Range (11 / 1600) (3 / 400) :=
  (Range.join
    (Range.join
      windowCell040
      windowCell041)
    (Range.join
      windowCell042
      (Range.join
        windowCell043
        windowCell044)))

end Erdos361.Row22
