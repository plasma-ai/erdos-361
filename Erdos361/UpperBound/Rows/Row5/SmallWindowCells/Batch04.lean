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
theorem smallWindowCell020 : SmallWindowRange (161957 / 25798500) (3290737 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (109 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (37087 / 103194000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (37087 / 103194000) + (1 - θ) * (-4882333 / 2063880000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (37087 / 103194000)) (y := (-4882333 / 2063880000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 56) ≤ θ * (746729 / 165110400) + (1 - θ) * (27507049 / 6604416000) := by
    have he : t 56 = θ * (1434689 / 20638800) + (1 - θ) * (27507049 / 412776000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1434689, 20638799⟩) (B := ⟨746729, 165110399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨27507049, 412775999⟩) (B := ⟨27507049, 6604415999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 56) ≤ T7.windowLev (t 56) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 54) - P (t 55)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 54)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 54) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 55) - P (t 56)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 6)) (v := (t 55)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 55) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 48) - P (t 49)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 13)) (v := (t 48)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 48) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 41) - P (t 42)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 20)) (v := (t 41)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 41) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 27) - P (t 28)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 27)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 27) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 56)) +
      (194 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 56)) +
        (194 / 13) * a ≤
        1 * (θ * (37087 / 103194000) + (1 - θ) * 0) +
        1 * (θ * (746729 / 165110400) + (1 - θ) * (27507049 / 6604416000)) +
        (194 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (1057823489 / 10732176000) + (1 - θ) * (42645748777 / 429287040000) := by rw [hθ]; ring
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
    1 * hr29 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell021 : SmallWindowRange (3290737 / 515970000) (1671167 / 257985000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (107 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (1699141 / 2063880000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (1699141 / 2063880000) + (1 - θ) * (-1910869 / 1031940000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (1699141 / 2063880000)) (y := (-1910869 / 1031940000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 54) ≤ θ * (83569667 / 15479100000) + (1 - θ) * (38972797 / 7739550000) := by
    have he : t 54 = θ * (157279667 / 2063880000) + (1 - θ) * (75827797 / 1031940000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨157279667, 2063879999⟩) (B := ⟨83569667, 15479099999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨75827797, 1031939999⟩) (B := ⟨38972797, 7739549999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 54) ≤ T7.windowLev (t 54) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 53) - P (t 54)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 53)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 53) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 54)) +
      (189 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 54)) +
        (189 / 13) * a ≤
        1 * (θ * (1699141 / 2063880000) + (1 - θ) * 0) +
        1 * (θ * (83569667 / 15479100000) + (1 - θ) * (38972797 / 7739550000)) +
        (189 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (39821101417 / 402456600000) + (1 - θ) * (9982163251 / 100614150000) := by rw [hθ]; ring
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
    1 * hr28 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell022 : SmallWindowRange (1671167 / 257985000) (3393931 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (105 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (13633 / 9828000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (13633 / 9828000) + (1 - θ) * (-24331 / 19656000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (13633 / 9828000)) (y := (-24331 / 19656000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 53) ≤ θ * (42315131 / 7739550000) + (1 - θ) * (79109383 / 15479100000) := by
    have he : t 53 = θ * (79170131 / 1031940000) + (1 - θ) * (152819383 / 2063880000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨79170131, 1031939999⟩) (B := ⟨42315131, 7739549999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨152819383, 2063879999⟩) (B := ⟨79109383, 15479099999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 53) ≤ T7.windowLev (t 53) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 53)) +
      (371 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 53)) +
        (371 / 26) * a ≤
        1 * (θ * (13633 / 9828000) + (1 - θ) * 0) +
        1 * (θ * (42315131 / 7739550000) + (1 - θ) * (79109383 / 15479100000)) +
        (371 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (19979417791 / 201228300000) + (1 - θ) * (9957823997 / 100614150000) := by rw [hθ]; ring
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
    (1 / 2) * hr28 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell023 : SmallWindowRange (3393931 / 515970000) (430691 / 64496250) := by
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
  have hc1 : T7.windowLev (t 53) ≤ θ * (19138657 / 3869775000) + (1 - θ) * (4408129 / 1031940000) := by
    have he : t 53 = θ * (37566157 / 515970000) + (1 - θ) * (8707879 / 128992500) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨37566157, 515969999⟩) (B := ⟨19138657, 3869774999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨8707879, 128992499⟩) (B := ⟨4408129, 1031939999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 53) ≤ T7.windowLev (t 53) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 52) - P (t 53)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 52)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 52) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 26) - P (t 27)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 26)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 26) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 53)) +
      (371 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 53)) +
        (371 / 26) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (19138657 / 3869775000) + (1 - θ) * (4408129 / 1031940000)) +
        (371 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (19882436179 / 201228300000) + (1 - θ) * (89039771 / 894348000) := by rw [hθ]; ring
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
    (1 / 2) * hr28 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell024 : SmallWindowRange (430691 / 64496250) (27977 / 4127760) := by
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
  have hc1 : T7.windowLev (t 52) ≤ θ * (190861 / 37209375) + (1 - θ) * (283 / 63504) := by
    have he : t 52 = θ * (736097 / 9922500) + (1 - θ) * (1369 / 19845) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨736097, 9922499⟩) (B := ⟨190861, 37209374⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1369, 19844⟩) (B := ⟨283, 63503⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 52) ≤ T7.windowLev (t 52) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 51) - P (t 52)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 51)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 51) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 50) - P (t 51)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 50)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 50) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 49) - P (t 50)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 49)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 49) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 48) - P (t 49)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 48)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 48) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 47) - P (t 48)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 47)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 47) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 46) - P (t 47)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 46)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 46) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 45) - P (t 46)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 45)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 45) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 44) - P (t 45)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 44)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 44) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 43) - P (t 44)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 43)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 43) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 42) - P (t 43)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 42)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 42) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 41) - P (t 42)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 41)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 41) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 40) - P (t 41)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 40)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 40) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 39) - P (t 40)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 39)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 39) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 38) - P (t 39)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 38)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 38) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 37) - P (t 38)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 37)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 37) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 19) - P (t 20)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 19)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 20) - P (t 21)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 20)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 21) - P (t 22)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 21)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 21) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 22) - P (t 23)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 22)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 22) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 23) - P (t 24)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 23)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 23) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 24) - P (t 25)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 24)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 24) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 25) - P (t 26)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 25)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 25) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 52)) +
      14 * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 52)) +
        14 * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        1 * (θ * (190861 / 37209375) + (1 - θ) * (283 / 63504)) +
        14 * a := by
          linarith only [hc0, hc1]
      _ = θ * (47703748 / 483721875) + (1 - θ) * (136691 / 1375920) := by rw [hθ]; ring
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
    1 * hr27 + hcost

theorem smallWindowBatch04 : SmallWindowRange (161957 / 25798500) (27977 / 4127760) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell020
      smallWindowCell021)
    (SmallWindowRange.join
      smallWindowCell022
      (SmallWindowRange.join
        smallWindowCell023
        smallWindowCell024)))

end Erdos361.Row5
