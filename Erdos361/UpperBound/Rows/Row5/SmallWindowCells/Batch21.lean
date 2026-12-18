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
theorem smallWindowCell105 : SmallWindowRange (31 / 1000) (63 / 2000) := by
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
  have hr1 : (P (t 12) - P (t 13)) ≤ (P (t 11) - P (t 12)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hc2 : T7.windowLev (t 11) ≤ θ * (3819 / 637000) + (1 - θ) * (183 / 35000) := by
    have he : t 11 = θ * (563 / 7000) + (1 - θ) * (1049 / 14000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨563, 6999⟩) (B := ⟨3819, 636999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1049, 13999⟩) (B := ⟨183, 34999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 11) ≤ T7.windowLev (t 11) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 13 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 13 - a = θ * (-11 / 875) + (1 - θ) * (-137 / 7000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-11 / 875)) (y := (-137 / 7000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 13) ≤ max 0 (t 13 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 11) - P (t 12)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 11)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 11) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 1) - P (t 2)) + (P (t 10) - P (t 11)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 10)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 10) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 2) - P (t 3)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 3) - P (t 4)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 4) - P (t 5)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 5) - P (t 6)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (1 / 2) * (T7.windowLev (t 11)) +
      (1 / 2) * (max 0 (t 13 - a)) +
      3 * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (1 / 2) * (T7.windowLev (t 11)) +
        (1 / 2) * (max 0 (t 13 - a)) +
        3 * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (1 / 2) * (θ * (3819 / 637000) + (1 - θ) * (183 / 35000)) +
        (1 / 2) * (θ * 0 + (1 - θ) * 0) +
        3 * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (122301 / 1274000) + (1 - θ) * (3399 / 35000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 2) * hr1 +
    (1 / 2) * hr2 +
    (1 / 2) * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 +
    1 * hr7 +
    1 * hr8 +
    1 * hr9 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell106 : SmallWindowRange (63 / 2000) (4 / 125) := by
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
  have hr1 : (P (t 12) - P (t 13)) ≤ (P (t 11) - P (t 12)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hc2 : T7.windowLev (t 11) ≤ θ * (183 / 35000) + (1 - θ) * (379 / 84000) := by
    have he : t 11 = θ * (1049 / 14000) + (1 - θ) * (243 / 3500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1049, 13999⟩) (B := ⟨183, 34999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨243, 3499⟩) (B := ⟨379, 83999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 11) ≤ T7.windowLev (t 11) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 13 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 13 - a = θ * (-137 / 7000) + (1 - θ) * (-93 / 3500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-137 / 7000)) (y := (-93 / 3500)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 13) ≤ max 0 (t 13 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 11) - P (t 12)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 11)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 11) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 1) - P (t 2)) + (P (t 10) - P (t 11)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 10)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 10) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 2) - P (t 3)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 3) - P (t 4)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 4) - P (t 5)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 5) - P (t 6)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (1 / 2) * (T7.windowLev (t 11)) +
      (1 / 2) * (max 0 (t 13 - a)) +
      3 * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (1 / 2) * (T7.windowLev (t 11)) +
        (1 / 2) * (max 0 (t 13 - a)) +
        3 * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (1 / 2) * (θ * (183 / 35000) + (1 - θ) * (379 / 84000)) +
        (1 / 2) * (θ * 0 + (1 - θ) * 0) +
        3 * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (3399 / 35000) + (1 - θ) * (16507 / 168000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 2) * hr1 +
    (1 / 2) * hr2 +
    (1 / 2) * hr3 +
    1 * hr4 +
    1 * hr5 +
    1 * hr6 +
    1 * hr7 +
    1 * hr8 +
    1 * hr9 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell107 : SmallWindowRange (4 / 125) (13 / 400) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (23 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (13 / 1750) + (1 - θ) * (51 / 11200) := by
    have he : 59 / 140 - τ = θ * (13 / 1750) + (1 - θ) * (51 / 11200) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (13 / 1750)) (y := (51 / 11200)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 11) ≤ θ * (31 / 8000) + (1 - θ) * (19 / 5120) := by
    have he : t 11 = θ * (31 / 500) + (1 - θ) * (19 / 320) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨31, 499⟩) (B := ⟨31, 7999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨19, 319⟩) (B := ⟨19, 5119⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 11) ≤ T7.windowLev (t 11) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 10) - P (t 11)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 10)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 10) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 11)) +
      (11 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 11)) +
        (11 / 4) * a ≤
        1 * (θ * (13 / 1750) + (1 - θ) * (51 / 11200)) +
        1 * (θ * (31 / 8000) + (1 - θ) * (19 / 5120)) +
        (11 / 4) * a := by
          linarith only [hc0, hc1]
      _ = θ * (5561 / 56000) + (1 - θ) * (17497 / 179200) := by rw [hθ]; ring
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
    (1 / 2) * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell108 : SmallWindowRange (13 / 400) (33 / 1000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (23 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (51 / 11200) + (1 - θ) * (47 / 28000) := by
    have he : 59 / 140 - τ = θ * (51 / 11200) + (1 - θ) * (47 / 28000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (51 / 11200)) (y := (47 / 28000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 11) ≤ θ * (19 / 5120) + (1 - θ) * (227 / 64000) := by
    have he : t 11 = θ * (19 / 320) + (1 - θ) * (227 / 4000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨19, 319⟩) (B := ⟨19, 5119⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨227, 3999⟩) (B := ⟨227, 63999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 11) ≤ T7.windowLev (t 11) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 10) - P (t 11)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 10)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 10) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 11)) +
      (11 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 11)) +
        (11 / 4) * a ≤
        1 * (θ * (51 / 11200) + (1 - θ) * (47 / 28000)) +
        1 * (θ * (19 / 5120) + (1 - θ) * (227 / 64000)) +
        (11 / 4) * a := by
          linarith only [hc0, hc1]
      _ = θ * (17497 / 179200) + (1 - θ) * (42997 / 448000) := by rw [hθ]; ring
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
    (1 / 2) * hr7 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell109 : SmallWindowRange (33 / 1000) (67 / 2000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (23 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (47 / 28000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (47 / 28000) + (1 - θ) * (-67 / 56000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (47 / 28000)) (y := (-67 / 56000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 11) ≤ θ * (227 / 64000) + (1 - θ) * (433 / 128000) := by
    have he : t 11 = θ * (227 / 4000) + (1 - θ) * (433 / 8000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨227, 3999⟩) (B := ⟨227, 63999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨433, 7999⟩) (B := ⟨433, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 11) ≤ T7.windowLev (t 11) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 10) - P (t 11)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 10)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 10) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 9) - P (t 10)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 9)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 9) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 8) - P (t 9)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 8)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 8) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 7) - P (t 8)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 7)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 7) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 6) - P (t 7)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 6)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 6) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 5) - P (t 6)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 5)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 5) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 11)) +
      (11 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 11)) +
        (11 / 4) * a ≤
        1 * (θ * (47 / 28000) + (1 - θ) * 0) +
        1 * (θ * (227 / 64000) + (1 - θ) * (433 / 128000)) +
        (11 / 4) * a := by
          linarith only [hc0, hc1]
      _ = θ * (42997 / 448000) + (1 - θ) * (489 / 5120) := by rw [hθ]; ring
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
    (1 / 2) * hr7 + hcost

theorem smallWindowBatch21 : SmallWindowRange (31 / 1000) (67 / 2000) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell105
      smallWindowCell106)
    (SmallWindowRange.join
      smallWindowCell107
      (SmallWindowRange.join
        smallWindowCell108
        smallWindowCell109)))

end Erdos361.Row5
