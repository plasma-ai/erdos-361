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
theorem smallWindowCell070 : SmallWindowRange (27 / 2000) (7 / 500) := by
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
  have hr1 : (P (t 28) - P (t 29)) ≤ (P (t 27) - P (t 28)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hc2 : T7.windowLev (t 26) ≤ θ * (779 / 168000) + (1 - θ) * (201 / 56000) := by
    have he : t 26 = θ * (493 / 7000) + (1 - θ) * (201 / 3500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨493, 6999⟩) (B := ⟨779, 167999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨201, 3499⟩) (B := ⟨201, 55999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 26) ≤ T7.windowLev (t 26) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 30 - a) ≤ θ * (41 / 14000) + (1 - θ) * 0 := by
    have he : t 30 - a = θ * (41 / 14000) + (1 - θ) * (-11 / 875) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (41 / 14000)) (y := (-11 / 875)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 30) ≤ max 0 (t 30 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 1) - P (t 2)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 2) - P (t 3)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 3) - P (t 4)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 4) - P (t 5)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 5) - P (t 6)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 6) - P (t 7)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 7) - P (t 8)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 8) - P (t 9)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 9) - P (t 10)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 10) - P (t 11)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 11) - P (t 12)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 12) - P (t 13)) + (P (t 15) - P (t 16)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 15)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 15) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 13) - P (t 14)) + (P (t 14) - P (t 15)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 14)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 14) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (1 / 2) * (T7.windowLev (t 26)) +
      (1 / 2) * (max 0 (t 30 - a)) +
      7 * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (1 / 2) * (T7.windowLev (t 26)) +
        (1 / 2) * (max 0 (t 30 - a)) +
        7 * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (1 / 2) * (θ * (779 / 168000) + (1 - θ) * (201 / 56000)) +
        (1 / 2) * (θ * (41 / 14000) + (1 - θ) * 0) +
        7 * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (33023 / 336000) + (1 - θ) * (11177 / 112000) := by rw [hθ]; ring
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
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    1 * hr7 +
    1 * hr8 +
    1 * hr9 +
    1 * hr10 +
    1 * hr11 +
    1 * hr12 +
    1 * hr13 +
    1 * hr14 +
    1 * hr15 +
    1 * hr16 +
    1 * hr17 +
    1 * hr18 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell071 : SmallWindowRange (7 / 500) (29 / 2000) := by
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
  have hr1 : (P (t 28) - P (t 29)) ≤ (P (t 27) - P (t 28)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hc2 : T7.windowLev (t 25) ≤ θ * (1 / 210) + (1 - θ) * (33 / 8960) := by
    have he : t 25 = θ * (1 / 14) + (1 - θ) * (33 / 560) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1, 13⟩) (B := ⟨1, 209⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨33, 559⟩) (B := ⟨33, 8959⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 25) ≤ T7.windowLev (t 25) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 29 - a) ≤ θ * (1 / 700) + (1 - θ) * 0 := by
    have he : t 29 - a = θ * (1 / 700) + (1 - θ) * (-19 / 1400) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (1 / 700)) (y := (-19 / 1400)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 29) ≤ max 0 (t 29 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 1) - P (t 2)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 2) - P (t 3)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 3) - P (t 4)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 4) - P (t 5)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 5) - P (t 6)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 6) - P (t 7)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 7) - P (t 8)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 8) - P (t 9)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 9) - P (t 10)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 10) - P (t 11)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 11) - P (t 12)) + (P (t 15) - P (t 16)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 15)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 15) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 12) - P (t 13)) + (P (t 14) - P (t 15)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 14)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 14) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 13) - P (t 14)) + (P (t 13) - P (t 14)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 13)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 13) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (1 / 2) * (T7.windowLev (t 25)) +
      (1 / 2) * (max 0 (t 29 - a)) +
      (27 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (1 / 2) * (T7.windowLev (t 25)) +
        (1 / 2) * (max 0 (t 29 - a)) +
        (27 / 4) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (1 / 2) * (θ * (1 / 210) + (1 - θ) * (33 / 8960)) +
        (1 / 2) * (θ * (1 / 700) + (1 - θ) * 0) +
        (27 / 4) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (4099 / 42000) + (1 - θ) * (44673 / 448000) := by rw [hθ]; ring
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
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    1 * hr7 +
    1 * hr8 +
    1 * hr9 +
    1 * hr10 +
    1 * hr11 +
    1 * hr12 +
    1 * hr13 +
    1 * hr14 +
    1 * hr15 +
    1 * hr16 +
    1 * hr17 +
    (1 / 2) * hr18 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell072 : SmallWindowRange (29 / 2000) (3 / 200) := by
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
  have hr1 : (P (t 26) - P (t 27)) ≤ (P (t 25) - P (t 26)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 25
  have hc2 : T7.windowLev (t 24) ≤ θ * (22 / 4375) + (1 - θ) * (43 / 11200) := by
    have he : t 24 = θ * (257 / 3500) + (1 - θ) * (43 / 700) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨257, 3499⟩) (B := ⟨22, 4374⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨43, 699⟩) (B := ⟨43, 11199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 24) ≤ T7.windowLev (t 24) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 28 - a) ≤ θ * (13 / 14000) + (1 - θ) * 0 := by
    have he : t 28 - a = θ * (13 / 14000) + (1 - θ) * (-19 / 1400) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (13 / 14000)) (y := (-19 / 1400)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 28) ≤ max 0 (t 28 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 1) - P (t 2)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 2) - P (t 3)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 3) - P (t 4)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 4) - P (t 5)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 5) - P (t 6)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 6) - P (t 7)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 7) - P (t 8)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 8) - P (t 9)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 9) - P (t 10)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 10) - P (t 11)) + (P (t 15) - P (t 16)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 15)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 15) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 11) - P (t 12)) + (P (t 14) - P (t 15)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 14)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 14) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 12) - P (t 13)) + (P (t 13) - P (t 14)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 13)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 13) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (1 / 2) * (T7.windowLev (t 24)) +
      (1 / 2) * (max 0 (t 28 - a)) +
      (13 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (1 / 2) * (T7.windowLev (t 24)) +
        (1 / 2) * (max 0 (t 28 - a)) +
        (13 / 2) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (1 / 2) * (θ * (22 / 4375) + (1 - θ) * (43 / 11200)) +
        (1 / 2) * (θ * (13 / 14000) + (1 - θ) * 0) +
        (13 / 2) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (3403 / 35000) + (1 - θ) * (2227 / 22400) := by rw [hθ]; ring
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
    (1 / 2) * hr4 +
    (1 / 2) * hr5 +
    (1 / 2) * hr6 +
    (1 / 2) * hr7 +
    1 * hr8 +
    1 * hr9 +
    1 * hr10 +
    1 * hr11 +
    1 * hr12 +
    1 * hr13 +
    1 * hr14 +
    1 * hr15 +
    1 * hr16 +
    1 * hr17 +
    1 * hr18 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell073 : SmallWindowRange (3 / 200) (31 / 2000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (45 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (3 / 1120) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (3 / 1120) + (1 - θ) * (-33 / 11200) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (3 / 1120)) (y := (-33 / 11200)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : (P (t 25) - P (t 26)) ≤ (P (t 24) - P (t 25)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hc2 : T7.windowLev (t 24) ≤ θ * (47 / 12800) + (1 - θ) * (419 / 128000) := by
    have he : t 24 = θ * (47 / 800) + (1 - θ) * (419 / 8000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨47, 799⟩) (B := ⟨47, 12799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨419, 7999⟩) (B := ⟨419, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 24) ≤ T7.windowLev (t 24) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 27 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 27 - a = θ * (-1 / 800) + (1 - θ) * (-77 / 8000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-1 / 800)) (y := (-77 / 8000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 27) ≤ max 0 (t 27 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 2) - P (t 3)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 3) - P (t 4)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 4) - P (t 5)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 5) - P (t 6)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 6) - P (t 7)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 7) - P (t 8)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 8) - P (t 9)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 9) - P (t 10)) + (P (t 15) - P (t 16)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 15)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 15) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 10) - P (t 11)) + (P (t 14) - P (t 15)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 14)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 14) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 11) - P (t 12)) + (P (t 13) - P (t 14)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 13)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 13) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 12) - P (t 13)) + (P (t 12) - P (t 13)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 12)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 12) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (2 / 3) * (T7.windowLev (t 24)) +
      (1 / 3) * (max 0 (t 27 - a)) +
      (25 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (2 / 3) * (T7.windowLev (t 24)) +
        (1 / 3) * (max 0 (t 27 - a)) +
        (25 / 4) * a ≤
        1 * (θ * (3 / 1120) + (1 - θ) * 0) +
        (2 / 3) * (θ * (47 / 12800) + (1 - θ) * (419 / 128000)) +
        (1 / 3) * (θ * 0 + (1 - θ) * 0) +
        (25 / 4) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (13289 / 134400) + (1 - θ) * (19019 / 192000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 3) * hr1 +
    (2 / 3) * hr2 +
    (1 / 3) * hr3 +
    (2 / 3) * hr4 +
    (1 / 3) * hr5 +
    1 * hr6 +
    1 * hr7 +
    1 * hr8 +
    1 * hr9 +
    1 * hr10 +
    1 * hr11 +
    1 * hr12 +
    1 * hr13 +
    1 * hr14 +
    1 * hr15 +
    1 * hr16 +
    (1 / 2) * hr17 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell074 : SmallWindowRange (31 / 2000) (2 / 125) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (49 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (87 / 56000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (87 / 56000) + (1 - θ) * (-4 / 875) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (87 / 56000)) (y := (-4 / 875)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : (P (t 25) - P (t 26)) ≤ (P (t 24) - P (t 25)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hc2 : T7.windowLev (t 23) ≤ θ * (507 / 128000) + (1 - θ) * (29 / 8000) := by
    have he : t 23 = θ * (507 / 8000) + (1 - θ) * (29 / 500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨507, 7999⟩) (B := ⟨507, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨29, 499⟩) (B := ⟨29, 7999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 23) ≤ T7.windowLev (t 23) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 26 - a) ≤ θ * (11 / 8000) + (1 - θ) * 0 := by
    have he : t 26 - a = θ * (11 / 8000) + (1 - θ) * (-3 / 500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (11 / 8000)) (y := (-3 / 500)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 26) ≤ max 0 (t 26 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 2) - P (t 3)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 3) - P (t 4)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 4) - P (t 5)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 5) - P (t 6)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 6) - P (t 7)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 7) - P (t 8)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 8) - P (t 9)) + (P (t 15) - P (t 16)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 15)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 15) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 9) - P (t 10)) + (P (t 14) - P (t 15)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 14)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 14) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 10) - P (t 11)) + (P (t 13) - P (t 14)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 13)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 13) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 11) - P (t 12)) + (P (t 12) - P (t 13)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 12)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 12) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (2 / 3) * (T7.windowLev (t 23)) +
      (1 / 3) * (max 0 (t 26 - a)) +
      6 * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (2 / 3) * (T7.windowLev (t 23)) +
        (1 / 3) * (max 0 (t 26 - a)) +
        6 * a ≤
        1 * (θ * (87 / 56000) + (1 - θ) * 0) +
        (2 / 3) * (θ * (507 / 128000) + (1 - θ) * (29 / 8000)) +
        (1 / 3) * (θ * (11 / 8000) + (1 - θ) * 0) +
        6 * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (26249 / 268800) + (1 - θ) * (1181 / 12000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 3) * hr1 +
    (2 / 3) * hr2 +
    (1 / 3) * hr3 +
    (1 / 3) * hr4 +
    (2 / 3) * hr5 +
    1 * hr6 +
    1 * hr7 +
    1 * hr8 +
    1 * hr9 +
    1 * hr10 +
    1 * hr11 +
    1 * hr12 +
    1 * hr13 +
    1 * hr14 +
    1 * hr15 +
    1 * hr16 + hcost

theorem smallWindowBatch14 : SmallWindowRange (27 / 2000) (2 / 125) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell070
      smallWindowCell071)
    (SmallWindowRange.join
      smallWindowCell072
      (SmallWindowRange.join
        smallWindowCell073
        smallWindowCell074)))

end Erdos361.Row5
