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
theorem windowCell035 : Range (1 / 160) (51 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (83 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (27 / 4480) (769 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-83 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-83 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 48) ≤ rectangleMix θ η (49 / 8320) (3029 / 560000) (49 / 8320) (3029 / 560000) := by
    have he : t 48 = (1 / 4) + 0 * s + (-109 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-109 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨51, 639⟩) (B := ⟨49, 8319⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2441, 31999⟩) (B := ⟨3029, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨51, 639⟩) (B := ⟨49, 8319⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2441, 31999⟩) (B := ⟨3029, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 48) ≤ windowLev s (t 48) := by
    exact profile_le_windowLev (t := t 48) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 49) ≤ rectangleMix θ η (169 / 33600) (3511 / 768000) (169 / 33600) (3511 / 768000) := by
    have he : t 49 = (1 / 4) + 0 * s + (-113 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-113 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨47, 639⟩) (B := ⟨169, 33599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2237, 31999⟩) (B := ⟨3511, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨47, 639⟩) (B := ⟨169, 33599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2237, 31999⟩) (B := ⟨3511, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 49) ≤ windowLev s (t 49) := by
    exact profile_le_windowLev (t := t 49) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 48) - P (t 49)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 48)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 48) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 12)) + (P (t 36) - P (t 48)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr6 : (P (t 12) - P (t 24)) + (P (t 24) - P (t 36)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 12 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hsurplus48 : P (t 49) ≤ P (t 48) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 48 ≤ 49))
  have hcost : (486386984 / 852395697) * (max 0 (s - τ)) +
      (533950799 / 935751528) * (windowLev s (t 48)) +
      (401800729 / 935751528) * (windowLev s (t 49)) +
      (135535789723 / 11081144061) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (486386984 / 852395697) * (max 0 (s - τ)) +
        (533950799 / 935751528) * (windowLev s (t 48)) +
        (401800729 / 935751528) * (windowLev s (t 49)) +
        (135535789723 / 11081144061) * a ≤
        (486386984 / 852395697) * (rectangleMix θ η 0 0 (27 / 4480) (769 / 224000)) +
        (533950799 / 935751528) * (rectangleMix θ η (49 / 8320) (3029 / 560000) (49 / 8320) (3029 / 560000)) +
        (401800729 / 935751528) * (rectangleMix θ η (169 / 33600) (3511 / 768000) (169 / 33600) (3511 / 768000)) +
        (135535789723 / 11081144061) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (2115343788519777729331 / 25807780412260311628800) (857059391271274741148059 / 10323112164904124651520000) (2204095574397853481971 / 25807780412260311628800) (877281650038753334860699 / 10323112164904124651520000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (486386984 / 852395697) * hr0 +
    (366008713 / 852395697) * hr1 +
    (533950799 / 935751528) * hr2 +
    (401800729 / 935751528) * hr3 +
    (366008713 / 852395697) * hr4 +
    1 * hr5 +
    1 * hr6 +
    (13 / 29541873182532408) * hsurplus48 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell036 : Range (51 / 8000) (13 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (83 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (769 / 224000) (47 / 56000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-83 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-83 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 48) ≤ rectangleMix θ η (3029 / 560000) (2081 / 420000) (3029 / 560000) (2081 / 420000) := by
    have he : t 48 = (1 / 4) + 0 * s + (-109 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-109 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2441, 31999⟩) (B := ⟨3029, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨583, 7999⟩) (B := ⟨2081, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2441, 31999⟩) (B := ⟨3029, 559999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨583, 7999⟩) (B := ⟨2081, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 48) ≤ windowLev s (t 48) := by
    exact profile_le_windowLev (t := t 48) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 49) ≤ rectangleMix θ η (3511 / 768000) (531 / 128000) (3511 / 768000) (531 / 128000) := by
    have he : t 49 = (1 / 4) + 0 * s + (-113 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-113 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2237, 31999⟩) (B := ⟨3511, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨531, 7999⟩) (B := ⟨531, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2237, 31999⟩) (B := ⟨3511, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨531, 7999⟩) (B := ⟨531, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 49) ≤ windowLev s (t 49) := by
    exact profile_le_windowLev (t := t 49) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 48) - P (t 49)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 48)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 48) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 9)) + (P (t 39) - P (t 48)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 9) - P (t 18)) + (P (t 30) - P (t 39)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 18) - P (t 30)) + (P (t 18) - P (t 30)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 18 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hcost : (202992891 / 203352799) * (max 0 (s - τ)) +
      (202992891 / 203352799) * (windowLev s (t 48)) +
      (359908 / 203352799) * (windowLev s (t 49)) +
      (31725556000 / 2643586387) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (202992891 / 203352799) * (max 0 (s - τ)) +
        (202992891 / 203352799) * (windowLev s (t 48)) +
        (359908 / 203352799) * (windowLev s (t 49)) +
        (31725556000 / 2643586387) * a ≤
        (202992891 / 203352799) * (rectangleMix θ η 0 0 (769 / 224000) (47 / 56000)) +
        (202992891 / 203352799) * (rectangleMix θ η (3029 / 560000) (2081 / 420000) (3029 / 560000) (2081 / 420000)) +
        (359908 / 203352799) * (rectangleMix θ η (3511 / 768000) (531 / 128000) (3511 / 768000) (531 / 128000)) +
        (31725556000 / 2643586387) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (1455185570574269 / 17764900520640000) (18894458799001 / 227755134880000) (1516065168514079 / 17764900520640000) (19085272116541 / 227755134880000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (202992891 / 203352799) * hr0 +
    (359908 / 203352799) * hr1 +
    (202992891 / 203352799) * hr2 +
    (359908 / 203352799) * hr3 +
    (359908 / 203352799) * hr4 +
    1 * hr5 +
    1 * hr6 +
    (1 / 2) * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell037 : Range (13 / 2000) (53 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (81 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (229 / 56000) (349 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-81 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-81 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 47) ≤ rectangleMix θ η (2263 / 420000) (8303 / 1680000) (2263 / 420000) (8303 / 1680000) := by
    have he : t 47 = (1 / 4) + 0 * s + (-107 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-107 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨609, 7999⟩) (B := ⟨2263, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2329, 31999⟩) (B := ⟨8303, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨609, 7999⟩) (B := ⟨2263, 419999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2329, 31999⟩) (B := ⟨8303, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 47) ≤ windowLev s (t 47) := by
    exact profile_le_windowLev (t := t 47) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 48) ≤ rectangleMix θ η (871 / 192000) (2117 / 512000) (871 / 192000) (2117 / 512000) := by
    have he : t 48 = (1 / 4) + 0 * s + (-111 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-111 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨557, 7999⟩) (B := ⟨871, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2117, 31999⟩) (B := ⟨2117, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨557, 7999⟩) (B := ⟨871, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2117, 31999⟩) (B := ⟨2117, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 48) ≤ windowLev s (t 48) := by
    exact profile_le_windowLev (t := t 48) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 47) - P (t 48)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 47)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 47) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 9)) + (P (t 38) - P (t 47)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 9) - P (t 18)) + (P (t 29) - P (t 38)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 18) - P (t 27)) + (P (t 20) - P (t 29)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 18 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 0) - P (t 10)) + (P (t 37) - P (t 47)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr9 : (P (t 10) - P (t 20)) + (P (t 27) - P (t 37)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hcost : (2456785 / 2935809) * (max 0 (s - τ)) +
      (2456785 / 2935809) * (windowLev s (t 47)) +
      (479024 / 2935809) * (windowLev s (t 48)) +
      (139014767 / 11743236) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (2456785 / 2935809) * (max 0 (s - τ)) +
        (2456785 / 2935809) * (windowLev s (t 47)) +
        (479024 / 2935809) * (windowLev s (t 48)) +
        (139014767 / 11743236) * a ≤
        (2456785 / 2935809) * (rectangleMix θ η 0 0 (229 / 56000) (349 / 224000)) +
        (2456785 / 2935809) * (rectangleMix θ η (2263 / 420000) (8303 / 1680000) (2263 / 420000) (8303 / 1680000)) +
        (479024 / 2935809) * (rectangleMix θ η (871 / 192000) (2117 / 512000) (871 / 192000) (2117 / 512000)) +
        (139014767 / 11743236) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (40539989339 / 493215912000) (20526738517 / 246607956000) (21113900317 / 246607956000) (166786162031 / 1972863648000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (2456785 / 2935809) * hr0 +
    (479024 / 2935809) * hr1 +
    (2456785 / 2935809) * hr2 +
    (479024 / 2935809) * hr3 +
    (479024 / 2935809) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    (1 / 2) * hr8 +
    (1 / 2) * hr9 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell038 : Range (53 / 8000) (27 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (43 / 200) + 0 * s + (101 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (769 / 224000) (31 / 112000) := by
    have he : s - τ = (-43 / 200) + 1 * s + (-101 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-43 / 200) 1 (-101 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 46) ≤ rectangleMix θ η (16253 / 2912000) (4393 / 840000) (16253 / 2912000) (4393 / 840000) := by
    have he : t 46 = (43 / 200) + 0 * s + (-83 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-83 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2481, 31999⟩) (B := ⟨16253, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1199, 15999⟩) (B := ⟨4393, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2481, 31999⟩) (B := ⟨16253, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1199, 15999⟩) (B := ⟨4393, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 46) ≤ windowLev s (t 46) := by
    exact profile_le_windowLev (t := t 46) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 9)) + (P (t 37) - P (t 46)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 9) - P (t 18)) + (P (t 28) - P (t 37)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr4 : (P (t 18) - P (t 28)) + (P (t 18) - P (t 28)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 18 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 46)) +
      (23 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 46)) +
        (23 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 (769 / 224000) (31 / 112000)) +
        1 * (rectangleMix θ η (16253 / 2912000) (4393 / 840000) (16253 / 2912000) (4393 / 840000)) +
        (23 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (238111 / 2912000) (34799 / 420000) (8861 / 104000) (139661 / 1680000) := by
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

set_option maxHeartbeats 8000000 in
theorem windowCell039 : Range (27 / 4000) (11 / 1600) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (77 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (647 / 112000) (151 / 44800) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-77 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-77 / 4)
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
  have hr3 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr4 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr5 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr6 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr7 : P (t 10) - P (t 11) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 10)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 14) - P (t 15) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 14)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr10 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr11 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr12 : P (t 26) - P (t 27) ≤ P (t 25) - P (t 26) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 25
  have hr13 : P (t 27) - P (t 28) ≤ P (t 26) - P (t 27) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 26
  have hr14 : P (t 27) - P (t 28) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 27)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr15 : P (t 28) - P (t 29) ≤ P (t 27) - P (t 28) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hr16 : P (t 29) - P (t 30) ≤ P (t 28) - P (t 29) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 28
  have hr17 : P (t 29) - P (t 30) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 29)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr19 : P (t 30) - P (t 31) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 30)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr21 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr22 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr23 : P (t 33) - P (t 34) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 33)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr25 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr26 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr27 : P (t 37) - P (t 38) ≤ P (t 36) - P (t 37) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 36
  have hr28 : P (t 38) - P (t 39) ≤ P (t 37) - P (t 38) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 37
  have hc29 : windowLev s (t 44) ≤ rectangleMix θ η (9251 / 1456000) (3443 / 582400) (9251 / 1456000) (3443 / 582400) := by
    have he : t 44 = (1 / 4) + 0 * s + (-99 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-99 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1327, 15999⟩) (B := ⟨9251, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨511, 6399⟩) (B := ⟨3443, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1327, 15999⟩) (B := ⟨9251, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨511, 6399⟩) (B := ⟨3443, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr29 : P (t 44) ≤ windowLev s (t 44) := by
    exact profile_le_windowLev (t := t 44) hP h420 hs₁ hs₂ ha.le hex
  have hc30 : windowLev s (t 46) ≤ rectangleMix θ η (1733 / 384000) (423 / 102400) (1733 / 384000) (423 / 102400) := by
    have he : t 46 = (1 / 4) + 0 * s + (-107 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-107 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1111, 15999⟩) (B := ⟨1733, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨423, 6399⟩) (B := ⟨423, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1111, 15999⟩) (B := ⟨1733, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨423, 6399⟩) (B := ⟨423, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr30 : P (t 46) ≤ windowLev s (t 46) := by
    exact profile_le_windowLev (t := t 46) hP h420 hs₁ hs₂ ha.le hex
  have hc31 : windowLev s (t 47) ≤ rectangleMix θ η (1003 / 256000) (379 / 102400) (1003 / 256000) (379 / 102400) := by
    have he : t 47 = (1 / 4) + 0 * s + (-111 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-111 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1003, 15999⟩) (B := ⟨1003, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨379, 6399⟩) (B := ⟨379, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1003, 15999⟩) (B := ⟨1003, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨379, 6399⟩) (B := ⟨379, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr31 : P (t 47) ≤ windowLev s (t 47) := by
    exact profile_le_windowLev (t := t 47) hP h420 hs₁ hs₂ ha.le hex
  have hr32 : (P (t 39) - P (t 40)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr33 : (P (t 40) - P (t 41)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr34 : (P (t 41) - P (t 42)) + (windowMass P a s) ≤ (7 / 13) * a := by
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
  have hr35 : (P (t 42) - P (t 43)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 42)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 42) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 0) - P (t 4)) + (P (t 43) - P (t 47)) ≤ 2 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      4 0 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using h
  have hr37 : (P (t 0) - P (t 6)) + (P (t 40) - P (t 46)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      6 0 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr38 : (P (t 0) - P (t 10)) + (P (t 34) - P (t 44)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr39 : (P (t 4) - P (t 14)) + (P (t 30) - P (t 40)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 4 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr40 : (P (t 5) - P (t 15)) + (P (t 29) - P (t 39)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 5 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr41 : (P (t 7) - P (t 17)) + (P (t 27) - P (t 37)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 7 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr42 : (P (t 10) - P (t 20)) + (P (t 24) - P (t 34)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr43 : (P (t 11) - P (t 21)) + (P (t 23) - P (t 33)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 11 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr44 : (P (t 14) - P (t 24)) + (P (t 20) - P (t 30)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 14 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr45 : (P (t 15) - P (t 25)) + (P (t 19) - P (t 29)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 15 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr46 : (P (t 17) - P (t 27)) + (P (t 17) - P (t 27)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 17 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr47 : (P (t 11) - P (t 23)) + (P (t 22) - P (t 34)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 11 22 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 56)
  have hsurplus0 : P (t 6) ≤ P (t 0) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 0 ≤ 6))
  have hsurplus6 : P (t 7) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 7))
  have hsurplus7 : P (t 8) ≤ P (t 7) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 7 ≤ 8))
  have hsurplus8 : P (t 9) ≤ P (t 8) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 8 ≤ 9))
  have hsurplus9 : P (t 10) ≤ P (t 9) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 9 ≤ 10))
  have hsurplus11 : P (t 14) ≤ P (t 11) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 11 ≤ 14))
  have hsurplus15 : P (t 19) ≤ P (t 15) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 15 ≤ 19))
  have hsurplus19 : P (t 20) ≤ P (t 19) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 19 ≤ 20))
  have hsurplus20 : P (t 24) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 24))
  have hsurplus24 : P (t 25) ≤ P (t 24) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 24 ≤ 25))
  have hsurplus25 : P (t 26) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 26))
  have hsurplus26 : P (t 27) ≤ P (t 26) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 26 ≤ 27))
  have hsurplus28 : P (t 29) ≤ P (t 28) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 28 ≤ 29))
  have hsurplus31 : P (t 32) ≤ P (t 31) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 31 ≤ 32))
  have hsurplus32 : P (t 33) ≤ P (t 32) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 32 ≤ 33))
  have hsurplus34 : P (t 35) ≤ P (t 34) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 34 ≤ 35))
  have hsurplus35 : P (t 36) ≤ P (t 35) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 35 ≤ 36))
  have hsurplus37 : P (t 38) ≤ P (t 37) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 37 ≤ 38))
  have hsurplus38 : P (t 39) ≤ P (t 38) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 38 ≤ 39))
  have hsurplus39 : P (t 56) ≤ P (t 39) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 39 ≤ 56))
  have hcost : (483459 / 826667) * (max 0 (s - τ)) +
      (636407667 / 995817430) * (windowLev s (t 44)) +
      (234344771 / 702064902) * (windowLev s (t 46)) +
      (11105360 / 409403123) * (windowLev s (t 47)) +
      (1708555826436521979861279510629305143318638422286910861984835345975770991820636260601510229305524159121602613232193 / 151105999659454351153869675969603509211858282052617345375832081574924268288031086930102424016667504507718531640400) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (483459 / 826667) * (max 0 (s - τ)) +
        (636407667 / 995817430) * (windowLev s (t 44)) +
        (234344771 / 702064902) * (windowLev s (t 46)) +
        (11105360 / 409403123) * (windowLev s (t 47)) +
        (1708555826436521979861279510629305143318638422286910861984835345975770991820636260601510229305524159121602613232193 / 151105999659454351153869675969603509211858282052617345375832081574924268288031086930102424016667504507718531640400) * a ≤
        (483459 / 826667) * (rectangleMix θ η 0 0 (647 / 112000) (151 / 44800)) +
        (636407667 / 995817430) * (rectangleMix θ η (9251 / 1456000) (3443 / 582400) (9251 / 1456000) (3443 / 582400)) +
        (234344771 / 702064902) * (rectangleMix θ η (1733 / 384000) (423 / 102400) (1733 / 384000) (423 / 102400)) +
        (11105360 / 409403123) * (rectangleMix θ η (1003 / 256000) (379 / 102400) (1003 / 256000) (379 / 102400)) +
        (1708555826436521979861279510629305143318638422286910861984835345975770991820636260601510229305524159121602613232193 / 151105999659454351153869675969603509211858282052617345375832081574924268288031086930102424016667504507718531640400) * a := by
          linarith only [hc0, hc29, hc30, hc31]
      _ = rectangleMix θ η (594720507397854393513501162945590000854107868767065085207202362581770637499217279728709545822252464080096832245722437 / 7253087983653808855385744446540968442169197538525632578039939915596364877825492172644916352800040216370489518739200000) (160521419158040523942976370669102568949118824185184903221825353141928725764060093081530109031810767908493541714571019 / 1934156795641015694769531852410924917911786010273502020810650644159030634086797912705311027413344057698797204997120000) (619224578946589604388856559504193294369853852262572250890016360568353398021205475780387720735039136494736093391462837 / 7253087983653808855385744446540968442169197538525632578039939915596364877825492172644916352800040216370489518739200000) (164334005251661355310496890896149552278204494981497713132288942730773647803029920597041087302630744760230304654299819 / 1934156795641015694769531852410924917911786010273502020810650644159030634086797912705311027413344057698797204997120000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (483459 / 826667) * hr0 +
    (343208 / 826667) * hr1 +
    (76517437 / 237606881575912004522982) * hr2 +
    (166188541 / 995756306) * hr3 +
    (110809363 / 995909116) * hr4 +
    (117983703 / 530194571) * hr5 +
    (332428089 / 995909116) * hr6 +
    (6029337868652564470051596669 / 30125202458245074839163190564259690827039700) * hr7 +
    (3762268035738524147 / 43105463674802036824442588103481725) * hr8 +
    (166188541 / 995756306) * hr9 +
    (166188541 / 995756306) * hr10 +
    (87270801 / 522902782) * hr11 +
    (87270801 / 522902782) * hr12 +
    (99262039 / 594751002) * hr13 +
    (83079308989178818520871139810015595205395069 / 326647708781424447542777139811774063694759018739911024242200) * hr14 +
    (126729671 / 759329544) * hr15 +
    (166188541 / 995756306) * hr16 +
    (3762268035738524147 / 43105463674802036824442588103481725) * hr17 +
    (166188541 / 995756306) * hr18 +
    (336570839931787853863822378 / 2924754903244434830561936550553277994342775) * hr19 +
    (161371643 / 966894770) * hr20 +
    (87270801 / 522902782) * hr21 +
    (1793585 / 10746671) * hr22 +
    (8620813939597041059976153 / 650150971461036524274298789136504411472650) * hr23 +
    (110809363 / 995909116) * hr24 +
    (117983703 / 530194571) * hr25 +
    (80042299429523855357520111086533108 / 636005344581648642498833169810209054567381319494025) * hr26 +
    (234344771 / 702064902) * hr27 +
    (166188541 / 995756306) * hr28 +
    (636407667 / 995817430) * hr29 +
    (234344771 / 702064902) * hr30 +
    (11105360 / 409403123) * hr31 +
    (234344771 / 702064902) * hr32 +
    (11105360 / 409403123) * hr33 +
    (11105360 / 409403123) * hr34 +
    (11105360 / 409403123) * hr35 +
    (11105360 / 409403123) * hr36 +
    (234344771 / 702064902) * hr37 +
    (636407667 / 995817430) * hr38 +
    (11105360 / 409403123) * hr39 +
    (166188541 / 995756306) * hr40 +
    (93659327 / 336708650) * hr41 +
    (171026709 / 881478589) * hr42 +
    (166188541 / 995756306) * hr43 +
    (15825400 / 583409109) * hr44 +
    (151224997 / 906098841) * hr45 +
    (93659327 / 673417300) * hr46 +
    (166188541 / 995756306) * hr47 +
    (870369748 / 71556344380881008389782195) * hRemainder +
    (870369748 / 71556344380881008389782195) * hsurplus0 +
    (13502279993 / 202980325461619301800005170) * hsurplus6 +
    (327857024050003449844380007 / 3403281947464216029471040479044617517303900) * hsurplus7 +
    (166993491079254015446458843493969947 / 1804401612127834555596721663710695474446026337126900) * hsurplus8 +
    (180662537351802507831063305650714047 / 1804401612127834555596721663710695474446026337126900) * hsurplus9 +
    (2425630669531489091 / 30248947393152564374321070643016075) * hsurplus11 +
    (642146286258346474752999857 / 26038540451003817647377833034403452724787150) * hsurplus15 +
    (1778475188496354244302071066 / 13019270225501908823688916517201726362393575) * hsurplus19 +
    (1530423673531790413 / 29539617610614269437890831213829350) * hsurplus20 +
    (177340191179268848711684704575269281 / 3403906310262357735108640974705266785049170273212825) * hsurplus24 +
    (642146286258346474752999857 / 26038540451003817647377833034403452724787150) * hsurplus25 +
    (242309478804979185177455090029665749867361829 / 674825562914220048612771599521404691695104213087313809333550) * hsurplus26 +
    (177148314691670671441315682278407043 / 3295305507847713866073760458953618344923030684426600) * hsurplus28 +
    (146016021545743803041481495794206147 / 764681237787327899459267622795896351230608654550025) * hsurplus31 +
    (43879692013594951658959763705697777 / 169982875848489301573320683969354767257160700956150) * hsurplus32 +
    (327857024050003449844380007 / 3403281947464216029471040479044617517303900) * hsurplus34 +
    (166993491079254015446458843493969947 / 1804401612127834555596721663710695474446026337126900) * hsurplus35 +
    (870369748 / 71556344380881008389782195) * hsurplus37 +
    (13502279993 / 202980325461619301800005170) * hsurplus38 +
    (870369748 / 71556344380881008389782195) * hsurplus39 + hcost

theorem windowBatch07 : Range (1 / 160) (11 / 1600) :=
  (Range.join
    (Range.join
      windowCell035
      windowCell036)
    (Range.join
      windowCell037
      (Range.join
        windowCell038
        windowCell039)))

end Erdos361.Row22
