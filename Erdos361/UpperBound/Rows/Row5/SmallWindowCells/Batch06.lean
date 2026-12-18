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
theorem smallWindowCell030 : SmallWindowRange (375511 / 51597000) (3806707 / 515970000) := by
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
  have hr1 : (P (t 0) - P (t 1)) ≤ windowMass P a (59 / 140) := by
    have ht : t 0 ≤ (59 / 140 : ℝ) := (by norm_num [t, τ, windowHeight])
    have h := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1 ht
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc2 : T7.windowLev (t 48) ≤ θ * (156431 / 32248125) + (1 - θ) * (1460297 / 343980000) := by
    have he : t 48 = θ * (619987 / 8599500) + (1 - θ) * (2893547 / 42997500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨619987, 8599499⟩) (B := ⟨156431, 32248124⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨2893547, 42997499⟩) (B := ⟨1460297, 343979999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 48) ≤ T7.windowLev (t 48) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr3 : windowMass P a (59 / 140) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (59 / 140)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (59 / 140) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 1) - P (t 2)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 2) - P (t 3)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 3) - P (t 4)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 4) - P (t 5)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 5) - P (t 6)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 6) - P (t 7)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 7) - P (t 8)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 8) - P (t 9)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 9) - P (t 10)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 10) - P (t 11)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 11) - P (t 12)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 12) - P (t 13)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 13) - P (t 14)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 14) - P (t 15)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 15) - P (t 16)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 16) - P (t 17)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 17) - P (t 18)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 18) - P (t 19)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 19) - P (t 20)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 20) - P (t 21)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 21) - P (t 22)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 22) - P (t 23)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 23) - P (t 24)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 48)) +
      (168 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 48)) +
        (168 / 13) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (156431 / 32248125) + (1 - θ) * (1460297 / 343980000)) +
        (168 / 13) * a := by
          linarith only [hc0, hc2]
      _ = θ * (41462258 / 419225625) + (1 - θ) * (29689003 / 298116000) := by rw [hθ]; ring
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
    1 * hr24 +
    1 * hr25 +
    1 * hr26 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell031 : SmallWindowRange (3806707 / 515970000) (241144 / 32248125) := by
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
  have hc1 : T7.windowLev (t 47) ≤ θ * (20101771 / 3869775000) + (1 - θ) * (4726303 / 1031940000) := by
    have he : t 47 = θ * (38529271 / 515970000) + (1 - θ) * (9026053 / 128992500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨38529271, 515969999⟩) (B := ⟨20101771, 3869774999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨9026053, 128992499⟩) (B := ⟨4726303, 1031939999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 47) ≤ T7.windowLev (t 47) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 47)) +
      (329 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 47)) +
        (329 / 26) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (20101771 / 3869775000) + (1 - θ) * (4726303 / 1031940000)) +
        (329 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (19831391137 / 201228300000) + (1 - θ) * (88721597 / 894348000) := by rw [hθ]; ring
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
    1 * hr24 +
    (1 / 2) * hr25 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell032 : SmallWindowRange (241144 / 32248125) (3909901 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (91 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (464 / 354375) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (464 / 354375) + (1 - θ) * (-21901 / 22680000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (464 / 354375)) (y := (-21901 / 22680000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 46) ≤ θ * (869143 / 161240625) + (1 - θ) * (26213069 / 5159700000) := by
    have he : t 46 = θ * (3273911 / 42997500) + (1 - θ) * (50783069 / 687960000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨3273911, 42997499⟩) (B := ⟨869143, 161240624⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨50783069, 687959999⟩) (B := ⟨26213069, 5159699999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 46) ≤ T7.windowLev (t 46) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 46)) +
      (161 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 46)) +
        (161 / 13) * a ≤
        1 * (θ * (464 / 354375) + (1 - θ) * 0) +
        1 * (θ * (869143 / 161240625) + (1 - θ) * (26213069 / 5159700000)) +
        (161 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (23129371 / 232903125) + (1 - θ) * (6635710507 / 67076100000) := by rw [hθ]; ring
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
    1 * hr24 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell033 : SmallWindowRange (3909901 / 515970000) (1980749 / 257985000) := by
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
  have hc1 : T7.windowLev (t 46) ≤ θ * (9580777 / 1934887500) + (1 - θ) * (1126037 / 257985000) := by
    have he : t 46 = θ * (18794527 / 257985000) + (1 - θ) * (4401949 / 64496250) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨18794527, 257984999⟩) (B := ⟨9580777, 1934887499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨4401949, 64496249⟩) (B := ⟨1126037, 257984999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 46) ≤ T7.windowLev (t 46) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 46)) +
      (161 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 46)) +
        (161 / 13) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (9580777 / 1934887500) + (1 - θ) * (1126037 / 257985000)) +
        (161 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (9940611319 / 100614150000) + (1 - θ) * (11117969 / 111793500) := by rw [hθ]; ring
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
    1 * hr24 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell034 : SmallWindowRange (1980749 / 257985000) (802619 / 103194000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (89 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (617339 / 1031940000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (617339 / 1031940000) + (1 - θ) * (-671491 / 412776000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (617339 / 1031940000)) (y := (-671491 / 412776000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 45) ≤ θ * (449251 / 85050000) + (1 - θ) * (169381 / 34020000) := by
    have he : t 45 = θ * (854251 / 11340000) + (1 - θ) * (331381 / 4536000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨854251, 11339999⟩) (B := ⟨449251, 85049999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨331381, 4535999⟩) (B := ⟨169381, 34019999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 45) ≤ T7.windowLev (t 45) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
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
        1 * (θ * (617339 / 1031940000) + (1 - θ) * 0) +
        1 * (θ * (449251 / 85050000) + (1 - θ) * (169381 / 34020000)) +
        (315 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (19901387021 / 201228300000) + (1 - θ) * (285196607 / 2874690000) := by rw [hθ]; ring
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

theorem smallWindowBatch06 : SmallWindowRange (375511 / 51597000) (802619 / 103194000) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell030
      smallWindowCell031)
    (SmallWindowRange.join
      smallWindowCell032
      (SmallWindowRange.join
        smallWindowCell033
        smallWindowCell034)))

end Erdos361.Row5
