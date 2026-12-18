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
theorem windowCell110 : Range (3 / 125) (97 / 4000) := by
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
  have hc1 : max 0 ((t 15) - a) ≤ rectangleMix θ η 0 0 (3 / 1750) 0 := by
    have he : (t 15) - a = 0 + 1 * s + (-16) * a := by
      simp only [t, τ, windowHeight]
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-16)
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : P (t 15) - P (t 16) ≤ max 0 ((t 15) - a) := by
    have h := windowPrefix_le_site (t := (t 15)) hP
    have h₀ := profile_nonneg hP.toIsProfile ((t 15) - a)
    have hw : windowMass P a (t 15) ≤ max 0 ((t 15) - a) := by
      unfold windowMass
      linarith only [h, h₀]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hw
  have hc2 : windowLev s (t 13) ≤ rectangleMix θ η (203 / 48000) (767 / 192000) (19 / 3750) (3119 / 672000) := by
    have he : t 13 = 0 + 1 * s + (-13) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-13)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨403, 5999⟩) (B := ⟨203, 47999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨767, 11999⟩) (B := ⟨767, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨129, 1749⟩) (B := ⟨19, 3749⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1973, 27999⟩) (B := ⟨3119, 671999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 13) ≤ windowLev s (t 13) := by
    exact profile_le_windowLev (t := t 13) hP h420 hs₁ hs₂ ha.le hex
  have hr3 : (P (t 0) - P (t 2)) + (P (t 11) - P (t 13)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 11 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 2) - P (t 5)) + (P (t 8) - P (t 11)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 2 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 5) - P (t 8)) + (P (t 5) - P (t 8)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 5 5 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus15 : P (t 16) ≤ P (t 15) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 15 ≤ 16))
  have hcost : 1 * (max 0 (s - τ)) +
      (14257 / 11520) * (max 0 ((t 15) - a)) +
      1 * (windowLev s (t 13)) +
      (13 / 4) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (14257 / 11520) * (max 0 ((t 15) - a)) +
        1 * (windowLev s (t 13)) +
        (13 / 4) * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        (14257 / 11520) * (rectangleMix θ η 0 0 (3 / 1750) 0) +
        1 * (rectangleMix θ η (203 / 48000) (767 / 192000) (19 / 3750) (3119 / 672000)) +
        (13 / 4) * a := by
          linarith only [hc0, hc1, hc2]
      _ = rectangleMix θ η (3947 / 48000) (15899 / 192000) (114493 / 1344000) (56081 / 672000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (14257 / 11520) * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    (1 / 2) * hr5 +
    (14257 / 11520) * hsurplus15 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell111 : Range (97 / 4000) (39 / 1600) := by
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
  have hc1 : windowLev s (t 13) ≤ rectangleMix θ η (767 / 192000) (299 / 76800) (3119 / 672000) (1193 / 268800) := by
    have he : t 13 = 0 + 1 * s + (-13) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-13)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨767, 11999⟩) (B := ⟨767, 191999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨299, 4799⟩) (B := ⟨299, 76799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1973, 27999⟩) (B := ⟨3119, 671999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨771, 11199⟩) (B := ⟨1193, 268799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 13) ≤ windowLev s (t 13) := by
    exact profile_le_windowLev (t := t 13) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 3) - P (t 4)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 3) (t 9)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 9) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 4) - P (t 5)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := capRamp U S P a s (9 / 20) (1 / 50) _ _ hP hclass hs₁ hs₂ hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁]) hy (t 4) (t 8)
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 8) ≤ (1 / 2 : ℝ) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 0) - P (t 3)) + (P (t 10) - P (t 13)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 0 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr5 : (P (t 5) - P (t 8)) + (P (t 5) - P (t 8)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      3 5 5 (by decide) hP hclass hs₁ hs₂ ha hex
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
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (767 / 192000) (299 / 76800) (3119 / 672000) (1193 / 268800)) +
        (13 / 4) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (15899 / 192000) (6383 / 76800) (56081 / 672000) (22487 / 268800) := by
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
theorem windowCell112 : Range (39 / 1600) (49 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + (-1 / 8) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (39 / 12800) (49 / 16000) (39 / 12800) (49 / 16000) := by
    have he : s - τ = 0 + 0 * s + (1 / 8) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 (1 / 8)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 12) ≤ rectangleMix θ η (537 / 83200) (27233 / 4368000) (13037 / 1747200) (15787 / 2184000) := by
    have he : t 12 = 0 + 1 * s + (-97 / 8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-97 / 8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3211, 38399⟩) (B := ⟨537, 83199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3941, 47999⟩) (B := ⟨27233, 4367999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨8079, 89599⟩) (B := ⟨13037, 1747199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨9929, 111999⟩) (B := ⟨15787, 2183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 12) ≤ windowLev s (t 12) := by
    exact profile_le_windowLev (t := t 12) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 2) - P (t 4)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 4) - P (t 6)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 12)) +
      3 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 12)) +
        3 * a ≤
        1 * (rectangleMix θ η (39 / 12800) (49 / 16000) (39 / 12800) (49 / 16000)) +
        1 * (rectangleMix θ η (537 / 83200) (27233 / 4368000) (13037 / 1747200) (15787 / 2184000)) +
        3 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (13749 / 166400) (180829 / 2184000) (292249 / 3494400) (365999 / 4368000) := by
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
    1 * hr4 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell113 : Range (49 / 2000) (99 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := 0 + 1 * s + (-1 / 8) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (49 / 16000) (99 / 32000) (49 / 16000) (99 / 32000) := by
    have he : s - τ = 0 + 0 * s + (1 / 8) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 0 (1 / 8)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 12) ≤ rectangleMix θ η (27233 / 4368000) (50683 / 8736000) (15787 / 2184000) (29537 / 4368000) := by
    have he : t 12 = 0 + 1 * s + (-97 / 8) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-97 / 8)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨3941, 47999⟩) (B := ⟨27233, 4367999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨7591, 95999⟩) (B := ⟨50683, 8735999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨9929, 111999⟩) (B := ⟨15787, 2183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨19179, 223999⟩) (B := ⟨29537, 4367999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 12) ≤ windowLev s (t 12) := by
    exact profile_le_windowLev (t := t 12) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 2) - P (t 4)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 4) - P (t 6)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 12)) +
      3 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 12)) +
        3 * a ≤
        1 * (rectangleMix θ η (49 / 16000) (99 / 32000) (49 / 16000) (99 / 32000)) +
        1 * (rectangleMix θ η (27233 / 4368000) (50683 / 8736000) (15787 / 2184000) (29537 / 4368000)) +
        3 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (180829 / 2184000) (363179 / 4368000) (365999 / 4368000) (734749 / 8736000) := by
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
    1 * hr4 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell114 : Range (99 / 4000) (1 / 40) := by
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
  have hc1 : windowLev s (t 12) ≤ rectangleMix θ η (487 / 78000) (127 / 21840) (19 / 2625) (37 / 5460) := by
    have he : t 12 = 0 + 1 * s + (-12) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη 0 1 (-12)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨493, 5999⟩) (B := ⟨487, 77999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨19, 239⟩) (B := ⟨127, 21839⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨621, 6999⟩) (B := ⟨19, 2624⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨3, 34⟩) (B := ⟨37, 5459⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 12) ≤ windowLev s (t 12) := by
    exact profile_le_windowLev (t := t 12) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 2)) + (P (t 10) - P (t 12)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 0 10 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr3 : (P (t 2) - P (t 4)) + (P (t 8) - P (t 10)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 2 8 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hr4 : (P (t 4) - P (t 6)) + (P (t 6) - P (t 8)) ≤ 1 * a := by
    have h := windowBlock_prefix_le (C := (9 / 20)) (lo := (1 / 50)) (τ := τ)
      2 4 6 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 12)) +
      3 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 12)) +
        3 * a ≤
        1 * (rectangleMix θ η 0 0 0 0) +
        1 * (rectangleMix θ η (487 / 78000) (127 / 21840) (19 / 2625) (37 / 5460)) +
        3 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (12557 / 156000) (353 / 4368) (1369 / 16800) (893 / 10920) := by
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
    1 * hr4 + hcost

theorem windowBatch22 : Range (3 / 125) (1 / 40) :=
  (Range.join
    (Range.join
      windowCell110
      windowCell111)
    (Range.join
      windowCell112
      (Range.join
        windowCell113
        windowCell114)))

end Erdos361.Row22
