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
theorem windowCell020 : Range (11 / 2375) (107 / 22800) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (115 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (17 / 6650) (101 / 127680) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-115 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-115 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 67) ≤ rectangleMix θ η (823 / 166250) (3389 / 729600) (823 / 166250) (3389 / 729600) := by
    have he : t 67 = (1 / 4) + 0 * s + (-153 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-153 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨173, 2374⟩) (B := ⟨823, 166249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2143, 30399⟩) (B := ⟨3389, 729599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨173, 2374⟩) (B := ⟨823, 166249⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2143, 30399⟩) (B := ⟨3389, 729599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 67) ≤ windowLev s (t 67) := by
    exact profile_le_windowLev (t := t 67) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 16)) + (P (t 51) - P (t 67)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 0 51 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr3 : (P (t 16) - P (t 32)) + (P (t 35) - P (t 51)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 16 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr4 : (P (t 16) - P (t 35)) + (P (t 32) - P (t 51)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 16 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 67)) +
      (67 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 67)) +
        (67 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 (17 / 6650) (101 / 127680)) +
        1 * (rectangleMix θ η (823 / 166250) (3389 / 729600) (823 / 166250) (3389 / 729600)) +
        (67 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (27441 / 332500) (20247 / 243200) (1489 / 17500) (429227 / 5107200) := by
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
    (1 / 2) * hr4 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell021 : Range (107 / 22800) (271 / 57000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (113 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (2003 / 638400) (2239 / 1596000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-113 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-113 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 66) ≤ rectangleMix θ η (23701 / 4788000) (8479 / 1824000) (23701 / 4788000) (8479 / 1824000) := by
    have he : t 66 = (1 / 4) + 0 * s + (-151 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-151 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨6643, 91199⟩) (B := ⟨23701, 4787999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨16079, 227999⟩) (B := ⟨8479, 1823999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨6643, 91199⟩) (B := ⟨23701, 4787999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨16079, 227999⟩) (B := ⟨8479, 1823999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 66) ≤ windowLev s (t 66) := by
    exact profile_le_windowLev (t := t 66) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 67) ≤ rectangleMix θ η (127 / 29184) (2999 / 729600) (127 / 29184) (2999 / 729600) := by
    have he : t 67 = (1 / 4) + 0 * s + (-155 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-155 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1243, 18239⟩) (B := ⟨127, 29183⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2999, 45599⟩) (B := ⟨2999, 729599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1243, 18239⟩) (B := ⟨127, 29183⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2999, 45599⟩) (B := ⟨2999, 729599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 67) ≤ windowLev s (t 67) := by
    exact profile_le_windowLev (t := t 67) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 66) - P (t 67)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 66)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 66) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 16)) + (P (t 50) - P (t 66)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 0 50 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr6 : (P (t 16) - P (t 32)) + (P (t 34) - P (t 50)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 16 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr7 : (P (t 0) - P (t 17)) + (P (t 49) - P (t 66)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 49 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 17) - P (t 34)) + (P (t 32) - P (t 49)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 17 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (633125281 / 642053977) * (max 0 (s - τ)) +
      (633125281 / 642053977) * (windowLev s (t 66)) +
      (8928696 / 642053977) * (windowLev s (t 67)) +
      (275566157877 / 16693403402) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (633125281 / 642053977) * (max 0 (s - τ)) +
        (633125281 / 642053977) * (windowLev s (t 66)) +
        (8928696 / 642053977) * (windowLev s (t 67)) +
        (275566157877 / 16693403402) * a ≤
        (633125281 / 642053977) * (rectangleMix θ η 0 0 (2003 / 638400) (2239 / 1596000)) +
        (633125281 / 642053977) * (rectangleMix θ η (23701 / 4788000) (8479 / 1824000) (23701 / 4788000) (8479 / 1824000)) +
        (8928696 / 642053977) * (rectangleMix θ η (127 / 29184) (2999 / 729600) (127 / 29184) (2999 / 729600)) +
        (275566157877 / 16693403402) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (6586956808452821 / 79928015488776000) (1265512618580839 / 15224383902624000) (179848580166637 / 2103368828652000) (3002005116832803 / 35523562439456000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (633125281 / 642053977) * hr0 +
    (8928696 / 642053977) * hr1 +
    (633125281 / 642053977) * hr2 +
    (8928696 / 642053977) * hr3 +
    (8928696 / 642053977) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell022 : Range (271 / 57000) (139 / 28500) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (111 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (2011 / 532000) (99 / 266000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-111 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-111 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr3 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr4 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr5 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr6 : P (t 64) - P (t 65) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 64)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc7 : windowLev s (t 64) ≤ rectangleMix θ η (3319 / 592800) (5983 / 1197000) (3319 / 592800) (5983 / 1197000) := by
    have he : t 64 = (1 / 4) + 0 * s + (-145 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-145 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3541, 45599⟩) (B := ⟨3319, 592799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1669, 22799⟩) (B := ⟨5983, 1196999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨3541, 45599⟩) (B := ⟨3319, 592799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1669, 22799⟩) (B := ⟨5983, 1196999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 64) ≤ windowLev s (t 64) := by
    exact profile_le_windowLev (t := t 64) hP h420 hs₁ hs₂ ha.le hex
  have hc8 : windowLev s (t 65) ≤ rectangleMix θ η (59347 / 11970000) (3989 / 912000) (59347 / 11970000) (3989 / 912000) := by
    have he : t 65 = (1 / 4) + 0 * s + (-149 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-149 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨16621, 227999⟩) (B := ⟨59347, 11969999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨7789, 113999⟩) (B := ⟨3989, 911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨16621, 227999⟩) (B := ⟨59347, 11969999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨7789, 113999⟩) (B := ⟨3989, 911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 65) ≤ windowLev s (t 65) := by
    exact profile_le_windowLev (t := t 65) hP h420 hs₁ hs₂ ha.le hex
  have hr9 : (P (t 64) - P (t 65)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 64)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 64) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 0) - P (t 15)) + (P (t 50) - P (t 65)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      15 0 50 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 15) - P (t 30)) + (P (t 35) - P (t 50)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      15 15 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 0) - P (t 17)) + (P (t 47) - P (t 64)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 47 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 17) - P (t 34)) + (P (t 30) - P (t 47)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 17 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (886156629 / 889328938) * (max 0 (s - τ)) +
      (518531402 / 939388097) * (windowLev s (t 64)) +
      (420856695 / 939388097) * (windowLev s (t 65)) +
      (3149927804097828589175 / 195489454369915130724) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (886156629 / 889328938) * (max 0 (s - τ)) +
        (518531402 / 939388097) * (windowLev s (t 64)) +
        (420856695 / 939388097) * (windowLev s (t 65)) +
        (3149927804097828589175 / 195489454369915130724) * a ≤
        (886156629 / 889328938) * (rectangleMix θ η 0 0 (2011 / 532000) (99 / 266000)) +
        (518531402 / 939388097) * (rectangleMix θ η (3319 / 592800) (5983 / 1197000) (3319 / 592800) (5983 / 1197000)) +
        (420856695 / 939388097) * (rectangleMix θ η (59347 / 11970000) (3989 / 912000) (59347 / 11970000) (3989 / 912000)) +
        (3149927804097828589175 / 195489454369915130724) * a := by
          linarith only [hc0, hc7, hc8]
      _ = rectangleMix θ η (70216811255994717325421 / 857146069160397111636000) (25991240275846037860018501 / 312001169174384548635504000) (205646924634243853205351 / 2400008993649111912580800) (26106946799587154475845449 / 312001169174384548635504000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (886156629 / 889328938) * hr0 +
    (3172309 / 889328938) * hr1 +
    (1 / 9) * hr2 +
    (2 / 9) * hr3 +
    (1 / 3) * hr4 +
    (4 / 9) * hr5 +
    (1489 / 7518825168073658874) * hr6 +
    (518531402 / 939388097) * hr7 +
    (420856695 / 939388097) * hr8 +
    (3172309 / 889328938) * hr9 +
    (4 / 9) * hr10 +
    (4 / 9) * hr11 +
    (5 / 9) * hr12 +
    (5 / 9) * hr13 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell023 : Range (139 / 28500) (563 / 114000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (109 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (2243 / 798000) (3631 / 3192000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-109 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-109 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 16) - P (t 17) ≤ P (t 15) - P (t 16) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 15
  have hr2 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr3 : P (t 48) - P (t 49) ≤ P (t 47) - P (t 48) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 47
  have hr4 : P (t 49) - P (t 50) ≤ P (t 48) - P (t 49) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 48
  have hc5 : windowLev s (t 63) ≤ rectangleMix θ η (31861 / 5985000) (120437 / 23940000) (31861 / 5985000) (120437 / 23940000) := by
    have he : t 63 = (1 / 4) + 0 * s + (-143 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-143 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨8623, 113999⟩) (B := ⟨31861, 5984999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨33491, 455999⟩) (B := ⟨120437, 23939999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨8623, 113999⟩) (B := ⟨31861, 5984999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨33491, 455999⟩) (B := ⟨120437, 23939999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr5 : P (t 63) ≤ windowLev s (t 63) := by
    exact profile_le_windowLev (t := t 63) hP h420 hs₁ hs₂ ha.le hex
  have hc6 : windowLev s (t 64) ≤ rectangleMix θ η (4267 / 912000) (16039 / 3648000) (4267 / 912000) (16039 / 3648000) := by
    have he : t 64 = (1 / 4) + 0 * s + (-147 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-147 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2689, 37999⟩) (B := ⟨4267, 911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨10413, 151999⟩) (B := ⟨16039, 3647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2689, 37999⟩) (B := ⟨4267, 911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨10413, 151999⟩) (B := ⟨16039, 3647999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 64) ≤ windowLev s (t 64) := by
    exact profile_le_windowLev (t := t 64) hP h420 hs₁ hs₂ ha.le hex
  have hr7 : (P (t 0) - P (t 14)) + (P (t 50) - P (t 64)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      14 0 50 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr8 : (P (t 17) - P (t 31)) + (P (t 33) - P (t 47)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      14 17 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr9 : (P (t 0) - P (t 16)) + (P (t 47) - P (t 63)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 0 47 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr10 : (P (t 14) - P (t 30)) + (P (t 33) - P (t 49)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 14 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr11 : (P (t 15) - P (t 31)) + (P (t 32) - P (t 48)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 15 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr12 : (P (t 16) - P (t 32)) + (P (t 31) - P (t 47)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 16 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr13 : (P (t 16) - P (t 33)) + (P (t 30) - P (t 47)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 16 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (6 / 7) * (windowLev s (t 63)) +
      (1 / 7) * (windowLev s (t 64)) +
      (221 / 14) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (6 / 7) * (windowLev s (t 63)) +
        (1 / 7) * (windowLev s (t 64)) +
        (221 / 14) * a ≤
        1 * (rectangleMix θ η 0 0 (2243 / 798000) (3631 / 3192000)) +
        (6 / 7) * (rectangleMix θ η (31861 / 5985000) (120437 / 23940000) (31861 / 5985000) (120437 / 23940000)) +
        (1 / 7) * (rectangleMix θ η (4267 / 912000) (16039 / 3648000) (4267 / 912000) (16039 / 3648000)) +
        (221 / 14) * a := by
          linarith only [hc0, hc5, hc6]
      _ = rectangleMix θ η (966923 / 11760000) (3899591 / 47040000) (18999577 / 223440000) (25036303 / 297920000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 7) * hr1 +
    (1 / 7) * hr2 +
    (1 / 7) * hr3 +
    (1 / 7) * hr4 +
    (6 / 7) * hr5 +
    (1 / 7) * hr6 +
    (1 / 7) * hr7 +
    (1 / 7) * hr8 +
    (6 / 7) * hr9 +
    (1 / 7) * hr10 +
    (1 / 7) * hr11 +
    (3 / 7) * hr12 +
    (1 / 7) * hr13 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell024 : Range (563 / 114000) (1 / 200) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (107 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (11513 / 3192000) (11 / 5600) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-107 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-107 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 16) - P (t 17) ≤ P (t 15) - P (t 16) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 15
  have hr3 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr4 : P (t 47) - P (t 48) ≤ P (t 46) - P (t 47) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 46
  have hr5 : P (t 48) - P (t 49) ≤ P (t 47) - P (t 48) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 47
  have hc6 : windowLev s (t 62) ≤ rectangleMix θ η (42773 / 7980000) (71 / 14000) (42773 / 7980000) (71 / 14000) := by
    have he : t 62 = (1 / 4) + 0 * s + (-141 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-141 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨11539, 151999⟩) (B := ⟨42773, 7979999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨59, 799⟩) (B := ⟨71, 13999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨11539, 151999⟩) (B := ⟨42773, 7979999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨59, 799⟩) (B := ⟨71, 13999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 62) ≤ windowLev s (t 62) := by
    exact profile_le_windowLev (t := t 62) hP h420 hs₁ hs₂ ha.le hex
  have hc7 : windowLev s (t 63) ≤ rectangleMix θ η (3433 / 729600) (17 / 3840) (3433 / 729600) (17 / 3840) := by
    have he : t 63 = (1 / 4) + 0 * s + (-145 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-145 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨6473, 91199⟩) (B := ⟨3433, 729599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨11, 159⟩) (B := ⟨17, 3839⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨6473, 91199⟩) (B := ⟨3433, 729599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨11, 159⟩) (B := ⟨17, 3839⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr7 : P (t 63) ≤ windowLev s (t 63) := by
    exact profile_le_windowLev (t := t 63) hP h420 hs₁ hs₂ ha.le hex
  have hr8 : (P (t 62) - P (t 63)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 62)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 62) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 0) - P (t 14)) + (P (t 49) - P (t 63)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      14 0 49 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr10 : (P (t 17) - P (t 31)) + (P (t 32) - P (t 46)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      14 17 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr11 : (P (t 0) - P (t 16)) + (P (t 46) - P (t 62)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 0 46 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr12 : (P (t 14) - P (t 30)) + (P (t 32) - P (t 48)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 14 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr13 : (P (t 15) - P (t 31)) + (P (t 31) - P (t 47)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 15 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hr14 : (P (t 16) - P (t 32)) + (P (t 30) - P (t 46)) ≤ 8 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      16 16 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (16 : ℝ) / 2 = 8 by norm_num] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hsurplus62 : P (t 63) ≤ P (t 62) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 62 ≤ 63))
  have hcost : (268034441 / 316299743) * (max 0 (s - τ)) +
      (437491249 / 699779733) * (windowLev s (t 62)) +
      (262288484 / 699779733) * (windowLev s (t 63)) +
      (18991348607 / 1214457543) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (268034441 / 316299743) * (max 0 (s - τ)) +
        (437491249 / 699779733) * (windowLev s (t 62)) +
        (262288484 / 699779733) * (windowLev s (t 63)) +
        (18991348607 / 1214457543) * a ≤
        (268034441 / 316299743) * (rectangleMix θ η 0 0 (11513 / 3192000) (11 / 5600)) +
        (437491249 / 699779733) * (rectangleMix θ η (42773 / 7980000) (71 / 14000) (42773 / 7980000) (71 / 14000)) +
        (262288484 / 699779733) * (rectangleMix θ η (3433 / 729600) (17 / 3840) (3433 / 729600) (17 / 3840)) +
        (18991348607 / 1214457543) * a := by
          linarith only [hc0, hc6, hc7]
      _ = rectangleMix θ η (744581340356724368861903 / 9042433527919200842160000) (1316999102400468007981 / 15863918470033685688000) (34893242905892123153619541852717 / 408588485853632364448655937840000) (60702681540454805983752785159 / 716821905006372569208168312000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (268034441 / 316299743) * hr0 +
    (14255261 / 93419811) * hr1 +
    (2 / 9) * hr2 +
    (1 / 9) * hr3 +
    (2 / 9) * hr4 +
    (2 / 9) * hr5 +
    (437491249 / 699779733) * hr6 +
    (262288484 / 699779733) * hr7 +
    (14255261 / 93419811) * hr8 +
    (2 / 9) * hr9 +
    (2 / 9) * hr10 +
    (7 / 9) * hr11 +
    (2 / 9) * hr12 +
    (2 / 9) * hr13 +
    (1 / 3) * hr14 +
    (1 / 29548662210408573) * hShell +
    (1 / 21791096799496821) * hsurplus62 + hcost

theorem windowBatch04 : Range (11 / 2375) (1 / 200) :=
  (Range.join
    (Range.join
      windowCell020
      windowCell021)
    (Range.join
      windowCell022
      (Range.join
        windowCell023
        windowCell024)))

end Erdos361.Row22
