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
theorem smallWindowCell010 : SmallWindowRange (272317 / 51597000) (2774767 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (129 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (83969 / 68796000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (83969 / 68796000) + (1 - θ) * (-1378981 / 687960000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (83969 / 68796000)) (y := (-1378981 / 687960000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 65) ≤ θ * (7985473 / 1444716000) + (1 - θ) * (78765523 / 15479100000) := by
    have he : t 65 = θ * (15923473 / 206388000) + (1 - θ) * (152475523 / 2063880000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨15923473, 206387999⟩) (B := ⟨7985473, 1444715999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨152475523, 2063879999⟩) (B := ⟨78765523, 15479099999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 65) ≤ T7.windowLev (t 65) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 64) - P (t 65)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 64)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 64) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 63) - P (t 64)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 63)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 63) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 62) - P (t 63)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 62)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 62) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 61) - P (t 62)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 61)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 61) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 60) - P (t 61)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 60)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 60) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 59) - P (t 60)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 59)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 59) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 58) - P (t 59)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 58)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 58) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 57) - P (t 58)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 57)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 57) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 56) - P (t 57)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 56)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 56) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 55) - P (t 56)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 55)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 55) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 54) - P (t 55)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 54)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 54) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 27) - P (t 28)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 27)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 27) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 28) - P (t 29)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 28)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 28) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 29) - P (t 30)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 29)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 29) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 30) - P (t 31)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 30)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 30) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 31) - P (t 32)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 31)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 31) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 32) - P (t 33)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 32)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 32) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 65)) +
      (35 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 65)) +
        (35 / 2) * a ≤
        1 * (θ * (83969 / 68796000) + (1 - θ) * 0) +
        1 * (θ * (7985473 / 1444716000) + (1 - θ) * (78765523 / 15479100000)) +
        (35 / 2) * a := by
          linarith only [hc0, hc1]
      _ = θ * (17898019 / 180589500) + (1 - θ) * (767759099 / 7739550000) := by rw [hθ]; ring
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
    1 * hr26 +
    1 * hr27 +
    1 * hr28 +
    1 * hr29 +
    1 * hr30 +
    1 * hr31 +
    1 * hr32 +
    1 * hr33 +
    (1 / 2) * hr34 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell011 : SmallWindowRange (2774767 / 515970000) (706591 / 128992500) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (9 / 40) + (145 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (612757 / 412776000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (612757 / 412776000) + (1 - θ) * (-220889 / 103194000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (612757 / 412776000)) (y := (-220889 / 103194000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 65) ≤ θ * (15295759 / 3302208000) + (1 - θ) * (3527257 / 825552000) := by
    have he : t 65 = θ * (29054959 / 412776000) + (1 - θ) * (6967057 / 103194000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨29054959, 412775999⟩) (B := ⟨15295759, 3302207999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨6967057, 103193999⟩) (B := ⟨3527257, 825551999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 65) ≤ T7.windowLev (t 65) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 63) - P (t 64)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 63)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 63) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 62) - P (t 63)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 62)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 62) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 61) - P (t 62)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 61)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 61) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 60) - P (t 61)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 60)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 60) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 59) - P (t 60)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 59)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 59) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 58) - P (t 59)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 58)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 58) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 57) - P (t 58)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 57)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 57) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 56) - P (t 57)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 56)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 56) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 7) - P (t 8)) + (P (t 64) - P (t 65)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 7)) (v := (t 64)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 64) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 8) - P (t 9)) + (P (t 55) - P (t 56)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 55)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 55) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 8) - P (t 9)) + (P (t 64) - P (t 65)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 8)) (v := (t 64)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 64) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 9) - P (t 10)) + (P (t 54) - P (t 55)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 54)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 54) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 10) - P (t 11)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 11) - P (t 12)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 12) - P (t 13)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 13) - P (t 14)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 14) - P (t 15)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 15) - P (t 16)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 15) - P (t 16)) + (P (t 56) - P (t 57)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 15)) (v := (t 56)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 56) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 16) - P (t 17)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 16) - P (t 17)) + (P (t 55) - P (t 56)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 16)) (v := (t 55)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 55) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 17) - P (t 18)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 18) - P (t 19)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 19) - P (t 20)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 20) - P (t 21)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 21) - P (t 22)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 22) - P (t 23)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 23) - P (t 24)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 23) - P (t 24)) + (P (t 48) - P (t 49)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 23)) (v := (t 48)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 48) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 24) - P (t 25)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 24) - P (t 25)) + (P (t 47) - P (t 48)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 24)) (v := (t 47)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 47) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 25) - P (t 26)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 26) - P (t 27)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr35 : (P (t 27) - P (t 28)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 27)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 27) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 28) - P (t 29)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 28)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 28) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr37 : (P (t 29) - P (t 30)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 29)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 29) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr38 : (P (t 30) - P (t 31)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 30)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 30) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr39 : (P (t 31) - P (t 32)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 31)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 31) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr40 : (P (t 31) - P (t 32)) + (P (t 40) - P (t 41)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 31)) (v := (t 40)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 31) + windowMass P a (t 40) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr41 : (P (t 32) - P (t 33)) + (P (t 39) - P (t 40)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 32)) (v := (t 39)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 32) + windowMass P a (t 39) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 65)) +
      (451 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 65)) +
        (451 / 26) * a ≤
        1 * (θ * (612757 / 412776000) + (1 - θ) * 0) +
        1 * (θ * (15295759 / 3302208000) + (1 - θ) * (3527257 / 825552000)) +
        (451 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (3047939521 / 30663360000) + (1 - θ) * (1776010787 / 17886960000) := by rw [hθ]; ring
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
    (1 / 2) * hr9 +
    (1 / 2) * hr10 +
    (1 / 2) * hr11 +
    (1 / 2) * hr12 +
    1 * hr13 +
    1 * hr14 +
    1 * hr15 +
    1 * hr16 +
    1 * hr17 +
    1 * hr18 +
    (1 / 2) * hr19 +
    (1 / 2) * hr20 +
    (1 / 2) * hr21 +
    (1 / 2) * hr22 +
    1 * hr23 +
    1 * hr24 +
    1 * hr25 +
    1 * hr26 +
    1 * hr27 +
    1 * hr28 +
    (1 / 2) * hr29 +
    (1 / 2) * hr30 +
    (1 / 2) * hr31 +
    (1 / 2) * hr32 +
    1 * hr33 +
    1 * hr34 +
    1 * hr35 +
    1 * hr36 +
    1 * hr37 +
    1 * hr38 +
    (1 / 2) * hr39 +
    (1 / 2) * hr40 +
    (1 / 2) * hr41 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell012 : SmallWindowRange (706591 / 128992500) (2877961 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (125 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (205 / 825552) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (205 / 825552) + (1 - θ) * (-47497 / 16511040) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (205 / 825552)) (y := (-47497 / 16511040)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 63) ≤ θ * (20827943 / 3869775000) + (1 - θ) * (76758953 / 15479100000) := by
    have he : t 63 = θ * (39255443 / 515970000) + (1 - θ) * (150468953 / 2063880000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨39255443, 515969999⟩) (B := ⟨20827943, 3869774999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨150468953, 2063879999⟩) (B := ⟨76758953, 15479099999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 63) ≤ T7.windowLev (t 63) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 62) - P (t 63)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 62)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 62) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 61) - P (t 62)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 61)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 61) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 60) - P (t 61)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 60)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 60) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 59) - P (t 60)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 59)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 59) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 58) - P (t 59)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 58)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 58) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 57) - P (t 58)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 57)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 57) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 56) - P (t 57)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 56)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 56) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 55) - P (t 56)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 55)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 55) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 54) - P (t 55)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 54)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 54) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 27) - P (t 28)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 27)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 27) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 28) - P (t 29)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 28)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 28) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 29) - P (t 30)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 29)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 29) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 30) - P (t 31)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 30)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 30) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 31) - P (t 32)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 31)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 31) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 63)) +
      (441 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 63)) +
        (441 / 26) * a ≤
        1 * (θ * (205 / 825552) + (1 - θ) * 0) +
        1 * (θ * (20827943 / 3869775000) + (1 - θ) * (76758953 / 15479100000)) +
        (441 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (9914709823 / 100614150000) + (1 - θ) * (5008894601 / 50307075000) := by rw [hθ]; ring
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
    1 * hr26 +
    1 * hr27 +
    1 * hr28 +
    1 * hr29 +
    1 * hr30 +
    1 * hr31 +
    1 * hr32 +
    (1 / 2) * hr33 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell013 : SmallWindowRange (2877961 / 515970000) (1464779 / 257985000) := by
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
  have hc2 : T7.windowLev (t 62) ≤ θ * (10291709 / 1934887500) + (1 - θ) * (2326613 / 515970000) := by
    have he : t 62 = θ * (19505459 / 257985000) + (1 - θ) * (2238244 / 32248125) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨19505459, 257984999⟩) (B := ⟨10291709, 1934887499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨2238244, 32248124⟩) (B := ⟨2326613, 515969999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 62) ≤ T7.windowLev (t 62) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr3 : windowMass P a (59 / 140) + (P (t 61) - P (t 62)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (59 / 140)) (v := (t 61)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (59 / 140) + windowMass P a (t 61) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 1) - P (t 2)) + (P (t 60) - P (t 61)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 60)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 60) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 2) - P (t 3)) + (P (t 59) - P (t 60)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 59)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 59) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 3) - P (t 4)) + (P (t 58) - P (t 59)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 58)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 58) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 4) - P (t 5)) + (P (t 57) - P (t 58)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 57)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 57) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 5) - P (t 6)) + (P (t 56) - P (t 57)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 56)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 56) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 6) - P (t 7)) + (P (t 55) - P (t 56)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 55)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 55) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 7) - P (t 8)) + (P (t 54) - P (t 55)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 54)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 54) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 8) - P (t 9)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 9) - P (t 10)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 10) - P (t 11)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 11) - P (t 12)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 12) - P (t 13)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 13) - P (t 14)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 14) - P (t 15)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 15) - P (t 16)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 16) - P (t 17)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 17) - P (t 18)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 18) - P (t 19)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 19) - P (t 20)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 20) - P (t 21)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 21) - P (t 22)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 22) - P (t 23)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 23) - P (t 24)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 24) - P (t 25)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 25) - P (t 26)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 26) - P (t 27)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 27) - P (t 28)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 27)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 27) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 28) - P (t 29)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 28)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 28) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 29) - P (t 30)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 29)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 29) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 30) - P (t 31)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 30)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 30) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 62)) +
      (217 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 62)) +
        (217 / 13) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (10291709 / 1934887500) + (1 - θ) * (2326613 / 515970000)) +
        (217 / 13) * a := by
          linarith only [hc0, hc2]
      _ = θ * (9902931923 / 100614150000) + (1 - θ) * (44397337 / 447174000) := by rw [hθ]; ring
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
    1 * hr26 +
    1 * hr27 +
    1 * hr28 +
    1 * hr29 +
    1 * hr30 +
    1 * hr31 +
    1 * hr32 +
    1 * hr33 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell014 : SmallWindowRange (1464779 / 257985000) (596231 / 103194000) := by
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
  have hc1 : T7.windowLev (t 61) ≤ θ * (10156981 / 1934887500) + (1 - θ) * (3679009 / 825552000) := by
    have he : t 61 = θ * (19370731 / 257985000) + (1 - θ) * (7118809 / 103194000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨19370731, 257984999⟩) (B := ⟨10156981, 1934887499⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨7118809, 103193999⟩) (B := ⟨3679009, 825551999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 61) ≤ T7.windowLev (t 61) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 60) - P (t 61)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 60)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 60) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 59) - P (t 60)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 59)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 59) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 58) - P (t 59)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 58)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 58) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 57) - P (t 58)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 57)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 57) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 56) - P (t 57)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 56)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 56) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 55) - P (t 56)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 55)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 55) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 54) - P (t 55)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 54)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 54) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 27) - P (t 28)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 27)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 27) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 28) - P (t 29)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 28)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 28) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 29) - P (t 30)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 29)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 29) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 30) - P (t 31)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 30)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 30) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 61)) +
      (427 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 61)) +
        (427 / 26) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (10156981 / 1934887500) + (1 - θ) * (3679009 / 825552000)) +
        (427 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (9910072507 / 100614150000) + (1 - θ) * (71079311 / 715478400) := by rw [hθ]; ring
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
    1 * hr26 +
    1 * hr27 +
    1 * hr28 +
    1 * hr29 +
    1 * hr30 +
    1 * hr31 +
    (1 / 2) * hr32 + hcost

theorem smallWindowBatch02 : SmallWindowRange (272317 / 51597000) (596231 / 103194000) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell010
      smallWindowCell011)
    (SmallWindowRange.join
      smallWindowCell012
      (SmallWindowRange.join
        smallWindowCell013
        smallWindowCell014)))

end Erdos361.Row5
