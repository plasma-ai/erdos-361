module

public import Erdos361.UpperBound.Rows.Row5.SmallWindowRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fixed-cutoff small-window comparisons -/

@[expose] public section

open Filter

namespace Erdos361.Row5

open Shared Certificates Row22

set_option maxHeartbeats 8000000 in
theorem smallWindowCell115 : SmallWindowRange (9 / 250) (73 / 2000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (21 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (17 / 7000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (17 / 7000) + (1 - θ) * (-11 / 56000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (17 / 7000)) (y := (-11 / 56000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 10) ≤ θ * (59 / 16000) + (1 - θ) * (453 / 128000) := by
    have he : t 10 = θ * (59 / 1000) + (1 - θ) * (453 / 8000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨59, 999⟩) (B := ⟨59, 15999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨453, 7999⟩) (B := ⟨453, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 10) ≤ T7.windowLev (t 10) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 10)) +
      (5 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 10)) +
        (5 / 2) * a ≤
        1 * (θ * (17 / 7000) + (1 - θ) * 0) +
        1 * (θ * (59 / 16000) + (1 - θ) * (453 / 128000)) +
        (5 / 2) * a := by
          linarith only [hc0, hc1]
      _ = θ * (2153 / 22400) + (1 - θ) * (12133 / 128000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell116 : SmallWindowRange (73 / 2000) (37 / 1000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (59 / 140) + 0 * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * 0 + (1 - θ) * 0 := by
      simp only [τ]
      rw [hθ]
      norm_num
    rw [he]
    norm_num [max_def]
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 10) ≤ θ * (79 / 22400) + (1 - θ) * (9 / 2800) := by
    have he : t 10 = θ * (79 / 1400) + (1 - θ) * (9 / 175) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨79, 1399⟩) (B := ⟨79, 22399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨9, 174⟩) (B := ⟨9, 2799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 10) ≤ T7.windowLev (t 10) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 10)) +
      (5 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 10)) +
        (5 / 2) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (79 / 22400) + (1 - θ) * (9 / 2800)) +
        (5 / 2) * a := by
          linarith only [hc0, hc1]
      _ = θ * (2123 / 22400) + (1 - θ) * (67 / 700) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell117 : SmallWindowRange (37 / 1000) (3 / 80) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (59 / 140) + 0 * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * 0 + (1 - θ) * 0 := by
      simp only [τ]
      rw [hθ]
      norm_num
    rw [he]
    norm_num [max_def]
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 10) ≤ θ * (9 / 2800) + (1 - θ) * (13 / 4480) := by
    have he : t 10 = θ * (9 / 175) + (1 - θ) * (13 / 280) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨9, 174⟩) (B := ⟨9, 2799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨13, 279⟩) (B := ⟨13, 4479⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 10) ≤ T7.windowLev (t 10) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 10)) +
      (5 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 10)) +
        (5 / 2) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (9 / 2800) + (1 - θ) * (13 / 4480)) +
        (5 / 2) * a := by
          linarith only [hc0, hc1]
      _ = θ * (67 / 700) + (1 - θ) * (433 / 4480) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell118 : SmallWindowRange (3 / 80) (19 / 500) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (59 / 140) + 0 * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * 0 + (1 - θ) * 0 := by
      simp only [τ]
      rw [hθ]
      norm_num
    rw [he]
    norm_num [max_def]
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 10) ≤ θ * (13 / 4480) + (1 - θ) * (29 / 11200) := by
    have he : t 10 = θ * (13 / 280) + (1 - θ) * (29 / 700) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨13, 279⟩) (B := ⟨13, 4479⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨29, 699⟩) (B := ⟨29, 11199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 10) ≤ T7.windowLev (t 10) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 10)) +
      (5 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 10)) +
        (5 / 2) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (13 / 4480) + (1 - θ) * (29 / 11200)) +
        (5 / 2) * a := by
          linarith only [hc0, hc1]
      _ = θ * (433 / 4480) + (1 - θ) * (1093 / 11200) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell119 : SmallWindowRange (19 / 500) (77 / 2000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (59 / 140) + 0 * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * 0 + (1 - θ) * 0 := by
      simp only [τ]
      rw [hθ]
      norm_num
    rw [he]
    norm_num [max_def]
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : max 0 ((t 10) - a) ≤ θ * (3 / 875) + (1 - θ) * 0 := by
    have he : (t 10) - a = θ * (3 / 875) + (1 - θ) * (-29 / 14000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (3 / 875)) (y := (-29 / 14000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr1 : (P (t 10) - P (t 11)) ≤ max 0 ((t 10) - a) := by
    simpa only [t, windowHeight_single, Nat.reduceAdd] using windowMass_le_site (t := (t 10)) hP
  have hc2 : max 0 (t 11 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 11 - a = θ * (-121 / 3500) + (1 - θ) * (-71 / 1750) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-121 / 3500)) (y := (-71 / 1750)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr2 : P (t 11) ≤ max 0 (t 11 - a) := by
    exact windowPrefix_le_site hP
  have hr3 : (P (t 0) - P (t 1)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 1) - P (t 2)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 2) - P (t 3)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 3) - P (t 4)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 4) - P (t 5)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (max 0 ((t 10) - a)) +
      1 * (max 0 (t 11 - a)) +
      (5 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (max 0 ((t 10) - a)) +
        1 * (max 0 (t 11 - a)) +
        (5 / 2) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (3 / 875) + (1 - θ) * 0) +
        1 * (θ * 0 + (1 - θ) * 0) +
        (5 / 2) * a := by
          linarith only [hc0, hc1, hc2]
      _ = θ * (689 / 7000) + (1 - θ) * (77 / 800) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 +
    1 * hr7 + hcost

theorem smallWindowBatch23 : SmallWindowRange (9 / 250) (77 / 2000) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell115
      smallWindowCell116)
    (SmallWindowRange.join
      smallWindowCell117
      (SmallWindowRange.join
        smallWindowCell118
        smallWindowCell119)))

end Erdos361.Row5
