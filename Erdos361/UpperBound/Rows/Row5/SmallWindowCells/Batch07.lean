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
theorem smallWindowCell035 : SmallWindowRange (802619 / 103194000) (1016173 / 128992500) := by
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
  have hc1 : T7.windowLev (t 45) ≤ θ * (81901 / 17199000) + (1 - θ) * (48151 / 11466000) := by
    have he : t 45 = θ * (163801 / 2293200) + (1 - θ) * (47963 / 716625) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨163801, 2293199⟩) (B := ⟨81901, 17198999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨47963, 716624⟩) (B := ⟨48151, 11465999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 45) ≤ T7.windowLev (t 45) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 45)) +
      (315 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 45)) +
        (315 / 26) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (81901 / 17199000) + (1 - θ) * (48151 / 11466000)) +
        (315 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (88533847 / 894348000) + (1 - θ) * (330053 / 3312400) := by rw [hθ]; ring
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
    1 * hr18 +
    1 * hr19 +
    1 * hr20 +
    1 * hr21 +
    1 * hr22 +
    1 * hr23 +
    (1 / 2) * hr24 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell036 : SmallWindowRange (1016173 / 128992500) (4116289 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (87 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (14983 / 171990000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (14983 / 171990000) + (1 - θ) * (-1436381 / 687960000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (14983 / 171990000)) (y := (-1436381 / 687960000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 44) ≤ θ * (20125603 / 3869775000) + (1 - θ) * (75910279 / 15479100000) := by
    have he : t 44 = θ * (38553103 / 515970000) + (1 - θ) * (149620279 / 2063880000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨38553103, 515969999⟩) (B := ⟨20125603, 3869774999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨149620279, 2063879999⟩) (B := ⟨75910279, 15479099999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 44) ≤ T7.windowLev (t 44) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 44)) +
      (154 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 44)) +
        (154 / 13) * a ≤
        1 * (θ * (14983 / 171990000) + (1 - θ) * 0) +
        1 * (θ * (20125603 / 3869775000) + (1 - θ) * (75910279 / 15479100000)) +
        (154 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (9921469253 / 100614150000) + (1 - θ) * (20004088807 / 201228300000) := by rw [hθ]; ring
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
    1 * hr18 +
    1 * hr19 +
    1 * hr20 +
    1 * hr21 +
    1 * hr22 +
    1 * hr23 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell037 : SmallWindowRange (4116289 / 515970000) (2083943 / 257985000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (85 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (784687 / 412776000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (784687 / 412776000) + (1 - θ) * (-46231 / 206388000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (784687 / 412776000)) (y := (-46231 / 206388000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 43) ≤ θ * (28047619 / 5159700000) + (1 - θ) * (13275653 / 2579850000) := by
    have he : t 43 = θ * (52617619 / 687960000) + (1 - θ) * (25560653 / 343980000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨52617619, 687959999⟩) (B := ⟨28047619, 5159699999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨25560653, 343979999⟩) (B := ⟨13275653, 2579849999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 43) ≤ T7.windowLev (t 43) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 43)) +
      (301 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 43)) +
        (301 / 26) * a ≤
        1 * (θ * (784687 / 412776000) + (1 - θ) * 0) +
        1 * (θ * (28047619 / 5159700000) + (1 - θ) * (13275653 / 2579850000)) +
        (301 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (1910613037 / 19164600000) + (1 - θ) * (137871571 / 1397418750) := by rw [hθ]; ring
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
    1 * hr18 +
    1 * hr19 +
    1 * hr20 +
    1 * hr21 +
    1 * hr22 +
    (1 / 2) * hr23 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell038 : SmallWindowRange (2083943 / 257985000) (4219483 / 515970000) := by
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
  have hc1 : T7.windowLev (t 43) ≤ θ * (9898951 / 1934887500) + (1 - θ) * (18807731 / 4127760000) := by
    have he : t 43 = θ * (19112701 / 257985000) + (1 - θ) * (36006731 / 515970000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨19112701, 257984999⟩) (B := ⟨9898951, 1934887499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨36006731, 515969999⟩) (B := ⟨18807731, 4127759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 43) ≤ T7.windowLev (t 43) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 43)) +
      (301 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 43)) +
        (301 / 26) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (9898951 / 1934887500) + (1 - θ) * (18807731 / 4127760000)) +
        (301 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (9923748097 / 100614150000) + (1 - θ) * (354983869 / 3577392000) := by rw [hθ]; ring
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
    1 * hr18 +
    1 * hr19 +
    1 * hr20 +
    1 * hr21 +
    1 * hr22 +
    (1 / 2) * hr23 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell039 : SmallWindowRange (4219483 / 515970000) (106777 / 12899250) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (83 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (3590911 / 2063880000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (3590911 / 2063880000) + (1 - θ) * (-17291 / 51597000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (3590911 / 2063880000)) (y := (-17291 / 51597000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 42) ≤ θ * (16720789 / 3095820000) + (1 - θ) * (396091 / 77395500) := by
    have he : t 42 = θ * (31462789 / 412776000) + (1 - θ) * (764641 / 10319400) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨31462789, 412775999⟩) (B := ⟨16720789, 3095819999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨764641, 10319399⟩) (B := ⟨396091, 77395499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 42) ≤ T7.windowLev (t 42) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 42)) +
      (147 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 42)) +
        (147 / 13) * a ≤
        1 * (θ * (3590911 / 2063880000) + (1 - θ) * 0) +
        1 * (θ * (16720789 / 3095820000) + (1 - θ) * (396091 / 77395500)) +
        (147 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (1603590811 / 16098264000) + (1 - θ) * (99326497 / 1006141500) := by rw [hθ]; ring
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
    1 * hr18 +
    1 * hr19 +
    1 * hr20 +
    1 * hr21 +
    1 * hr22 + hcost

theorem smallWindowBatch07 : SmallWindowRange (802619 / 103194000) (106777 / 12899250) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell035
      smallWindowCell036)
    (SmallWindowRange.join
      smallWindowCell037
      (SmallWindowRange.join
        smallWindowCell038
        smallWindowCell039)))

end Erdos361.Row5
