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
theorem windowCell055 : Range (71 / 8000) (9 / 1000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (59 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1077 / 224000) (83 / 28000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-59 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-59 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc3 : windowLev s (t 34) ≤ rectangleMix θ η (16929 / 2912000) (383 / 70000) (16929 / 2912000) (383 / 70000) := by
    have he : t 34 = (1 / 4) + 0 * s + (-77 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-77 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2533, 31999⟩) (B := ⟨16929, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨307, 3999⟩) (B := ⟨383, 69999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2533, 31999⟩) (B := ⟨16929, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨307, 3999⟩) (B := ⟨383, 69999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 34) ≤ windowLev s (t 34) := by
    exact profile_le_windowLev (t := t 34) hP h420 hs₁ hs₂ ha.le hex
  have hc4 : windowLev s (t 35) ≤ rectangleMix θ η (3547 / 768000) (413 / 96000) (3547 / 768000) (413 / 96000) := by
    have he : t 35 = (1 / 4) + 0 * s + (-81 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-81 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2249, 31999⟩) (B := ⟨3547, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨271, 3999⟩) (B := ⟨413, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2249, 31999⟩) (B := ⟨3547, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨271, 3999⟩) (B := ⟨413, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr4 : P (t 35) ≤ windowLev s (t 35) := by
    exact profile_le_windowLev (t := t 35) hP h420 hs₁ hs₂ ha.le hex
  have hr5 : (P (t 34) - P (t 35)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 34)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 34) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 9) - P (t 16)) + (P (t 18) - P (t 25)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 18 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr7 : (P (t 0) - P (t 9)) + (P (t 25) - P (t 34)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 9) - P (t 18)) + (P (t 16) - P (t 25)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 9 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (449632462 / 689862885) * (max 0 (s - τ)) +
      (493165627 / 756655026) * (windowLev s (t 34)) +
      (263489399 / 756655026) * (windowLev s (t 35)) +
      (20089754280307809217 / 2312487558991427376) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (449632462 / 689862885) * (max 0 (s - τ)) +
        (493165627 / 756655026) * (windowLev s (t 34)) +
        (263489399 / 756655026) * (windowLev s (t 35)) +
        (20089754280307809217 / 2312487558991427376) * a ≤
        (449632462 / 689862885) * (rectangleMix θ η 0 0 (1077 / 224000) (83 / 28000)) +
        (493165627 / 756655026) * (rectangleMix θ η (16929 / 2912000) (383 / 70000) (16929 / 2912000) (383 / 70000)) +
        (263489399 / 756655026) * (rectangleMix θ η (3547 / 768000) (413 / 96000) (3547 / 768000) (413 / 96000)) +
        (20089754280307809217 / 2312487558991427376) * a := by
          linarith only [hc0, hc3, hc4]
      _ = rectangleMix θ η (128202781243207366111373 / 1553991639642239196672000) (80857876528605491889071 / 971244774776399497920000) (30600611901850672941966060546859 / 357347051929825166692076106240000) (761004812969896111903401923617 / 8933676298245629167301902656000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (449632462 / 689862885) * hr0 +
    (245597879 / 705276456) * hr1 +
    (5 / 29647276397325992) * hr2 +
    (493165627 / 756655026) * hr3 +
    (263489399 / 756655026) * hr4 +
    (245597879 / 705276456) * hr5 +
    (1 / 2) * hr6 +
    1 * hr7 +
    (1 / 2) * hr8 +
    (3 / 54060450073192840) * hShell + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell056 : Range (9 / 1000) (73 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (57 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (11 / 12000) 0 (209 / 28000) (1273 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-57 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-57 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 33) ≤ rectangleMix θ η (89 / 14560) (673 / 116480) (89 / 14560) (673 / 116480) := by
    have he : t 33 = (1 / 4) + 0 * s + (-75 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-75 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨13, 159⟩) (B := ⟨89, 14559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨101, 1279⟩) (B := ⟨673, 116479⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨13, 159⟩) (B := ⟨89, 14559⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨101, 1279⟩) (B := ⟨673, 116479⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 33) ≤ windowLev s (t 33) := by
    exact profile_le_windowLev (t := t 33) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 34) ≤ rectangleMix θ η (341 / 70000) (3499 / 768000) (341 / 70000) (3499 / 768000) := by
    have he : t 34 = (1 / 4) + 0 * s + (-79 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-79 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨289, 3999⟩) (B := ⟨341, 69999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2233, 31999⟩) (B := ⟨3499, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨289, 3999⟩) (B := ⟨341, 69999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2233, 31999⟩) (B := ⟨3499, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 34) ≤ windowLev s (t 34) := by
    exact profile_le_windowLev (t := t 34) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 33) - P (t 34)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 33)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 33) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 9) - P (t 16)) + (P (t 17) - P (t 24)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 9) - P (t 17)) + (P (t 16) - P (t 24)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 9 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr7 : (P (t 0) - P (t 9)) + (P (t 24) - P (t 33)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (1600 / 3819) * (max 0 (s - τ)) +
      (1600 / 3819) * (windowLev s (t 33)) +
      (2219 / 3819) * (windowLev s (t 34)) +
      (1700483 / 198588) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (1600 / 3819) * (max 0 (s - τ)) +
        (1600 / 3819) * (windowLev s (t 33)) +
        (2219 / 3819) * (windowLev s (t 34)) +
        (1700483 / 198588) * a ≤
        (1600 / 3819) * (rectangleMix θ η (11 / 12000) 0 (209 / 28000) (1273 / 224000)) +
        (1600 / 3819) * (rectangleMix θ η (89 / 14560) (673 / 116480) (89 / 14560) (673 / 116480)) +
        (2219 / 3819) * (rectangleMix θ η (341 / 70000) (3499 / 768000) (341 / 70000) (3499 / 768000)) +
        (1700483 / 198588) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (1727385397 / 20851740000) (1168808057 / 14047488000) (84980257 / 992940000) (1202254457 / 14047488000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (1600 / 3819) * hr0 +
    (2219 / 3819) * hr1 +
    (1600 / 3819) * hr2 +
    (2219 / 3819) * hr3 +
    (2219 / 3819) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    1 * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell057 : Range (73 / 8000) (37 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (43 / 200) + 0 * s + (71 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (211 / 96000) 0 (1959 / 224000) (731 / 112000) := by
    have he : s - τ = (-43 / 200) + 1 * s + (-71 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-43 / 200) 1 (-71 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 32) ≤ rectangleMix θ η (4157 / 624000) (1329 / 208000) (4157 / 624000) (1329 / 208000) := by
    have he : t 32 = (43 / 200) + 0 * s + (-57 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-57 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2719, 31999⟩) (B := ⟨4157, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1331, 15999⟩) (B := ⟨1329, 207999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2719, 31999⟩) (B := ⟨4157, 623999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1331, 15999⟩) (B := ⟨1329, 207999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 32) ≤ windowLev s (t 32) := by
    exact profile_le_windowLev (t := t 32) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 33) ≤ rectangleMix θ η (8989 / 1680000) (1427 / 280000) (8989 / 1680000) (1427 / 280000) := by
    have he : t 33 = (43 / 200) + 0 * s + (-61 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-61 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2427, 31999⟩) (B := ⟨8989, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1183, 15999⟩) (B := ⟨1427, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2427, 31999⟩) (B := ⟨8989, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1183, 15999⟩) (B := ⟨1427, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 33) ≤ windowLev s (t 33) := by
    exact profile_le_windowLev (t := t 33) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 32) - P (t 33)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 32)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 32) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 8)) + (P (t 24) - P (t 32)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 0 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr6 : (P (t 8) - P (t 16)) + (P (t 16) - P (t 24)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 8 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hcost : (4 / 11) * (max 0 (s - τ)) +
      (4 / 11) * (windowLev s (t 32)) +
      (7 / 11) * (windowLev s (t 33)) +
      (1193 / 143) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (4 / 11) * (max 0 (s - τ)) +
        (4 / 11) * (windowLev s (t 32)) +
        (7 / 11) * (windowLev s (t 33)) +
        (1193 / 143) * a ≤
        (4 / 11) * (rectangleMix θ η (211 / 96000) 0 (1959 / 224000) (731 / 112000)) +
        (4 / 11) * (rectangleMix θ η (4157 / 624000) (1329 / 208000) (4157 / 624000) (1329 / 208000)) +
        (7 / 11) * (rectangleMix θ η (8989 / 1680000) (1427 / 280000) (8989 / 1680000) (1427 / 280000)) +
        (1193 / 143) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (72823 / 880000) (473251 / 5720000) (1573283 / 18480000) (3407787 / 40040000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (4 / 11) * hr0 +
    (7 / 11) * hr1 +
    (4 / 11) * hr2 +
    (7 / 11) * hr3 +
    (7 / 11) * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell058 : Range (37 / 4000) (19 / 2000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (57 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (437 / 112000) (19 / 56000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-57 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-57 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hc2 : windowLev s (t 33) ≤ rectangleMix θ η (61 / 11200) (27 / 5600) (61 / 11200) (27 / 5600) := by
    have he : t 33 = (1 / 4) + 0 * s + (-75 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-75 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨49, 639⟩) (B := ⟨61, 11199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨23, 319⟩) (B := ⟨27, 5599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨49, 639⟩) (B := ⟨61, 11199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨23, 319⟩) (B := ⟨27, 5599⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr2 : P (t 33) ≤ windowLev s (t 33) := by
    exact profile_le_windowLev (t := t 33) hP h420 hs₁ hs₂ ha.le hex
  have hc3 : windowLev s (t 34) ≤ rectangleMix θ η (1631 / 384000) (499 / 128000) (1631 / 384000) (499 / 128000) := by
    have he : t 34 = (1 / 4) + 0 * s + (-79 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-79 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1077, 15999⟩) (B := ⟨1631, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨499, 7999⟩) (B := ⟨499, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1077, 15999⟩) (B := ⟨1631, 383999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨499, 7999⟩) (B := ⟨499, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr3 : P (t 34) ≤ windowLev s (t 34) := by
    exact profile_le_windowLev (t := t 34) hP h420 hs₁ hs₂ ha.le hex
  have hr4 : (P (t 33) - P (t 34)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 33)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 33) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 9) - P (t 16)) + (P (t 17) - P (t 24)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr6 : (P (t 9) - P (t 17)) + (P (t 16) - P (t 24)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 9 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr7 : (P (t 0) - P (t 9)) + (P (t 24) - P (t 33)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 0 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (73891 / 75347) * (max 0 (s - τ)) +
      (73891 / 75347) * (windowLev s (t 33)) +
      (1456 / 75347) * (windowLev s (t 34)) +
      (2489587 / 301388) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (73891 / 75347) * (max 0 (s - τ)) +
        (73891 / 75347) * (windowLev s (t 33)) +
        (1456 / 75347) * (windowLev s (t 34)) +
        (2489587 / 301388) * a ≤
        (73891 / 75347) * (rectangleMix θ η 0 0 (437 / 112000) (19 / 56000)) +
        (73891 / 75347) * (rectangleMix θ η (61 / 11200) (27 / 5600) (61 / 11200) (27 / 5600)) +
        (1456 / 75347) * (rectangleMix θ η (1631 / 384000) (499 / 128000) (1631 / 384000) (499 / 128000)) +
        (2489587 / 301388) * a := by
          linarith only [hc0, hc2, hc3]
      _ = rectangleMix θ η (2071707523 / 25316592000) (21961469 / 263714500) (33884041 / 395571750) (352787433 / 4219432000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (73891 / 75347) * hr0 +
    (1456 / 75347) * hr1 +
    (73891 / 75347) * hr2 +
    (1456 / 75347) * hr3 +
    (1456 / 75347) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    1 * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell059 : Range (19 / 2000) (77 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (43 / 200) + 0 * s + (69 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η (7 / 24000) 0 (383 / 56000) (1049 / 224000) := by
    have he : s - τ = (-43 / 200) + 1 * s + (-69 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-43 / 200) 1 (-69 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 5) - P (t 6) ≤ P (t 4) - P (t 5) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 4
  have hr3 : P (t 6) - P (t 7) ≤ P (t 5) - P (t 6) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 5
  have hr4 : P (t 7) - P (t 8) ≤ P (t 6) - P (t 7) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 6
  have hr5 : P (t 8) - P (t 9) ≤ P (t 7) - P (t 8) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 7
  have hr6 : P (t 8) - P (t 9) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 8)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 11) - P (t 12) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 11)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr9 : P (t 13) - P (t 14) ≤ P (t 12) - P (t 13) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 12
  have hr10 : P (t 13) - P (t 14) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 13)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 14) - P (t 15) ≤ P (t 13) - P (t 14) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 13
  have hr12 : P (t 16) - P (t 17) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 16)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr13 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr14 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr15 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr16 : P (t 21) - P (t 22) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 21)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr18 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr19 : P (t 23) - P (t 24) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 23)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr21 : P (t 26) - P (t 27) ≤ P (t 25) - P (t 26) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 25
  have hc22 : windowLev s (t 31) ≤ rectangleMix θ η (41 / 6240) (3677 / 582400) (41 / 6240) (3677 / 582400) := by
    have he : t 31 = (43 / 200) + 0 * s + (-55 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-55 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨27, 319⟩) (B := ⟨41, 6239⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨529, 6399⟩) (B := ⟨3677, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨27, 319⟩) (B := ⟨41, 6239⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨529, 6399⟩) (B := ⟨3677, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr22 : P (t 31) ≤ windowLev s (t 31) := by
    exact profile_le_windowLev (t := t 31) hP h420 hs₁ hs₂ ha.le hex
  have hc23 : windowLev s (t 32) ≤ rectangleMix θ η (731 / 140000) (8359 / 1680000) (731 / 140000) (8359 / 1680000) := by
    have he : t 32 = (43 / 200) + 0 * s + (-59 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-59 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨599, 7999⟩) (B := ⟨731, 139999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2337, 31999⟩) (B := ⟨8359, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨599, 7999⟩) (B := ⟨731, 139999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2337, 31999⟩) (B := ⟨8359, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr23 : P (t 32) ≤ windowLev s (t 32) := by
    exact profile_le_windowLev (t := t 32) hP h420 hs₁ hs₂ ha.le hex
  have hc24 : windowLev s (t 33) ≤ rectangleMix θ η (523 / 128000) (2029 / 512000) (523 / 128000) (2029 / 512000) := by
    have he : t 33 = (43 / 200) + 0 * s + (-63 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (43 / 200) 0 (-63 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨523, 7999⟩) (B := ⟨523, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2029, 31999⟩) (B := ⟨2029, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨523, 7999⟩) (B := ⟨523, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2029, 31999⟩) (B := ⟨2029, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr24 : P (t 33) ≤ windowLev s (t 33) := by
    exact profile_le_windowLev (t := t 33) hP h420 hs₁ hs₂ ha.le hex
  have hr25 : (P (t 28) - P (t 29)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 28)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 28) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 29) - P (t 30)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 29)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 29) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 0) - P (t 3)) + (P (t 30) - P (t 33)) ≤ (3 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      3 0 30 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr28 : (P (t 0) - P (t 5)) + (P (t 27) - P (t 32)) ≤ (5 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      5 0 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr29 : (P (t 0) - P (t 7)) + (P (t 24) - P (t 31)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 0 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr30 : (P (t 3) - P (t 10)) + (P (t 21) - P (t 28)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 3 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr31 : (P (t 4) - P (t 11)) + (P (t 20) - P (t 27)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 4 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr32 : (P (t 5) - P (t 12)) + (P (t 19) - P (t 26)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 5 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr33 : (P (t 7) - P (t 14)) + (P (t 17) - P (t 24)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 7 17 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr34 : (P (t 8) - P (t 15)) + (P (t 16) - P (t 23)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 8 16 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr35 : (P (t 9) - P (t 16)) + (P (t 15) - P (t 22)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 9 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr36 : (P (t 10) - P (t 17)) + (P (t 14) - P (t 21)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 10 14 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr37 : (P (t 11) - P (t 18)) + (P (t 13) - P (t 20)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 11 13 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr38 : (P (t 8) - P (t 17)) + (P (t 15) - P (t 24)) ≤ (9 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      9 8 15 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 40)
  have hsurplus0 : P (t 4) ≤ P (t 0) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 0 ≤ 4))
  have hsurplus4 : P (t 5) ≤ P (t 4) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 4 ≤ 5))
  have hsurplus5 : P (t 6) ≤ P (t 5) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 5 ≤ 6))
  have hsurplus6 : P (t 7) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 7))
  have hsurplus7 : P (t 8) ≤ P (t 7) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 7 ≤ 8))
  have hsurplus9 : P (t 11) ≤ P (t 9) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 9 ≤ 11))
  have hsurplus12 : P (t 13) ≤ P (t 12) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 12 ≤ 13))
  have hsurplus14 : P (t 15) ≤ P (t 14) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 14 ≤ 15))
  have hsurplus15 : P (t 16) ≤ P (t 15) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 15 ≤ 16))
  have hsurplus17 : P (t 18) ≤ P (t 17) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 17 ≤ 18))
  have hsurplus18 : P (t 19) ≤ P (t 18) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 18 ≤ 19))
  have hsurplus19 : P (t 20) ≤ P (t 19) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 19 ≤ 20))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus22 : P (t 23) ≤ P (t 22) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 22 ≤ 23))
  have hsurplus24 : P (t 25) ≤ P (t 24) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 24 ≤ 25))
  have hsurplus25 : P (t 26) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 26))
  have hsurplus26 : P (t 27) ≤ P (t 26) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 26 ≤ 27))
  have hsurplus27 : P (t 31) ≤ P (t 27) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 27 ≤ 31))
  have hsurplus31 : P (t 32) ≤ P (t 31) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 31 ≤ 32))
  have hsurplus32 : P (t 40) ≤ P (t 32) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 32 ≤ 40))
  have hcost : (18304646 / 39478477) * (max 0 (s - τ)) +
      (45611277 / 78443479) * (windowLev s (t 31)) +
      (38827459 / 258201347) * (windowLev s (t 32)) +
      (21173831 / 78956954) * (windowLev s (t 33)) +
      (1865905659106583751642372138073887329099481902803445904164966465237708197149435572325460857103713665571284058483870878822448293 / 231032085633192151979497933781550651765422568519899585789888063943487014543241747587567718979910365215199094881667254560913880) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (18304646 / 39478477) * (max 0 (s - τ)) +
        (45611277 / 78443479) * (windowLev s (t 31)) +
        (38827459 / 258201347) * (windowLev s (t 32)) +
        (21173831 / 78956954) * (windowLev s (t 33)) +
        (1865905659106583751642372138073887329099481902803445904164966465237708197149435572325460857103713665571284058483870878822448293 / 231032085633192151979497933781550651765422568519899585789888063943487014543241747587567718979910365215199094881667254560913880) * a ≤
        (18304646 / 39478477) * (rectangleMix θ η (7 / 24000) 0 (383 / 56000) (1049 / 224000)) +
        (45611277 / 78443479) * (rectangleMix θ η (41 / 6240) (3677 / 582400) (41 / 6240) (3677 / 582400)) +
        (38827459 / 258201347) * (rectangleMix θ η (731 / 140000) (8359 / 1680000) (731 / 140000) (8359 / 1680000)) +
        (21173831 / 78956954) * (rectangleMix θ η (523 / 128000) (2029 / 512000) (523 / 128000) (2029 / 512000)) +
        (1865905659106583751642372138073887329099481902803445904164966465237708197149435572325460857103713665571284058483870878822448293 / 231032085633192151979497933781550651765422568519899585789888063943487014543241747587567718979910365215199094881667254560913880) * a := by
          linarith only [hc0, hc22, hc23, hc24]
      _ = rectangleMix θ η (130135525753560175687316200915203573637390889441704422219356339057090460305358911393250873086198024014827401392915478005455819279716248727661449 / 1576209794568197243493047108965079170206715754680767012381609368128148515002073758984790864000271242619339581904225945759634586796117645048064000) (181250087235455812725812960104897304385079506751455757105633004549672895079313174359920981582916703685172143101025205465367750597373843270570811 / 2178035352494236191008574186933563944285643588286150780745496581413441584366501921506256466618556626164905604085839488686040519936453473157324800) (134920706752074332126753718119653705117210297565211777446396112863288525387214193480988577029785621411514111666507409777916087316990428775795849 / 1576209794568197243493047108965079170206715754680767012381609368128148515002073758984790864000271242619339581904225945759634586796117645048064000) (13879055884037539935728347789011932437239610248417353640040934957998286737064043333720636385426660644002717558900835459634224396069881047844621 / 162539951678674342612580163203997309275048028976578416473544521001003103310932979216884810941683330310813851051182051394480635816153244265472000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (18304646 / 39478477) * hr0 +
    (21173831 / 39478477) * hr1 +
    (46024001 / 816154983) * hr2 +
    (93336606 / 902815145) * hr3 +
    (10486677 / 69736063) * hr4 +
    (5149261 / 205454515) * hr5 +
    (4445773216072200263626109349894884478763 / 102633749214342106018942499407330992731758503786902807160) * hr6 +
    (577101077110782031691743702423683727039927302613423 / 4409334761377756152800604173109561293587199498020023743074650925080) * hr7 +
    (71000417 / 944300955) * hr8 +
    (5120780 / 544848343) * hr9 +
    (279638315267202360927194624806012243896868163956883 / 27443687487828299169900816497161530322777153966812647690182637529240) * hr10 +
    (73555201 / 978279417) * hr11 +
    (6931976822636206096336491 / 241769814516533145839958765399838348373080) * hr12 +
    (45544979 / 692280315) * hr13 +
    (58523421 / 778357715) * hr14 +
    (58523421 / 778357715) * hr15 +
    (20641735563286206126896179024257040325623102532094146413759 / 170872441517189336738854804351670376217940453575889857540964707031788653720) * hr16 +
    (71000417 / 944300955) * hr17 +
    (48076437 / 959120255) * hr18 +
    (3159572161810453090527576181296413 / 35892163164528143813138463885943183491571481678430) * hr19 +
    (40828990 / 868836683) * hr20 +
    (87822247 / 934424165) * hr21 +
    (45611277 / 78443479) * hr22 +
    (38827459 / 258201347) * hr23 +
    (21173831 / 78956954) * hr24 +
    (21173831 / 78956954) * hr25 +
    (21173831 / 78956954) * hr26 +
    (21173831 / 78956954) * hr27 +
    (10486677 / 69736063) * hr28 +
    (204181761 / 351157186) * hr29 +
    (21173831 / 78956954) * hr30 +
    (33695467 / 597530043) * hr31 +
    (127852867 / 906898594) * hr32 +
    (174265597 / 425923726) * hr33 +
    (23419369 / 934428280) * hr34 +
    (24993685 / 997243183) * hr35 +
    (21173831 / 78956954) * hr36 +
    (58917000 / 447767023) * hr37 +
    (67316703 / 895307797) * hr38 +
    (5557721 / 1599210880544911386195202) * hRemainder +
    (2726724 / 483380781952656417596243) * hsurplus0 +
    (1114512776465825087968570 / 26192638734963114477435753191956352701263) * hsurplus4 +
    (66061137840216440406472906835727 / 4881337572289876191660198934196392309038172702510) * hsurplus5 +
    (2594024776407458386664628478802101 / 236486683255260697006959897632774668243493943992370) * hsurplus6 +
    (133458535065786036434320876552187 / 9325148937537158594407148072380044455392693529670) * hsurplus7 +
    (265926254842178683417951900545509125668331 / 17435870106046097293135070183797046491886075332206244381320) * hsurplus9 +
    (24509513878308759514085978329814302338764560344023 / 407545987265451785181188455007153691552034278488496369475593428040) * hsurplus12 +
    (5640475842990465015750708731917693 / 236518433193432182773490836319393631340659600894360) * hsurplus14 +
    (68382020437185990 / 258735549523964691907610892726661) * hsurplus15 +
    (41739540395630802740068737014881662452269 / 7128791173872966721989853147067104601038227160546784666520) * hsurplus17 +
    (823656659810019505204726492649915774968733 / 7128791173872966721989853147067104601038227160546784666520) * hsurplus18 +
    (18797615412493268633729355004556900381540626142041 / 3634476605539449582491494054245685447950200108108556032229505018840) * hsurplus19 +
    (265926254842178683417951900545509125668331 / 17435870106046097293135070183797046491886075332206244381320) * hsurplus20 +
    (38901754327197026424972467611615678114149875539379 / 211137209253975970587649000805312115605750395172441255696180735880) * hsurplus22 +
    (4246527129934953340271981 / 296685207213381885162390676097049424208286) * hsurplus24 +
    (3626583487291046243950729363163623 / 277229827018216344868992796915770867179558431631190) * hsurplus25 +
    (153486316236413791 / 3870220969111403922347436060300795) * hsurplus26 +
    (2726724 / 483380781952656417596243) * hsurplus27 +
    (49476465 / 431921335855639106162858) * hsurplus31 +
    (5557721 / 1599210880544911386195202) * hsurplus32 + hcost

theorem windowBatch11 : Range (71 / 8000) (77 / 8000) :=
  (Range.join
    (Range.join
      windowCell055
      windowCell056)
    (Range.join
      windowCell057
      (Range.join
        windowCell058
        windowCell059)))

end Erdos361.Row22
