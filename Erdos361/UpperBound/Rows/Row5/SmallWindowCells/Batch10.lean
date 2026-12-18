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
theorem smallWindowCell050 : SmallWindowRange (95741 / 10319400) (9625697 / 1031940000) := by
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
  have hr1 : (P (t 42) - P (t 43)) ≤ (P (t 41) - P (t 42)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 41
  have hc2 : T7.windowLev (t 38) ≤ θ * (11461 / 2579850) + (1 - θ) * (17357257 / 4127760000) := by
    have he : t 38 = θ * (177683 / 2579850) + (1 - θ) * (34556257 / 515970000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨177683, 2579849⟩) (B := ⟨11461, 2579849⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨34556257, 515969999⟩) (B := ⟨17357257, 4127759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 38) ≤ T7.windowLev (t 38) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 45 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 45 - a = θ * (-13799 / 2579850) + (1 - θ) * (-3946531 / 515970000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-13799 / 2579850)) (y := (-3946531 / 515970000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 45) ≤ max 0 (t 45 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 41) - P (t 42)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 0)) (v := (t 41)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 41) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 43) - P (t 44)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 0)) (v := (t 43)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 43) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 0) - P (t 1)) + (P (t 44) - P (t 45)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 0)) (v := (t 44)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 44) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 1) - P (t 2)) + (P (t 40) - P (t 41)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 1)) (v := (t 40)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 40) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 41) - P (t 42)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 1)) (v := (t 41)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 41) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 2) - P (t 3)) + (P (t 39) - P (t 40)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 2)) (v := (t 39)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 39) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 3) - P (t 4)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 3) - P (t 4)) + (P (t 38) - P (t 39)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 3)) (v := (t 38)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 38) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 4) - P (t 5)) + (P (t 37) - P (t 38)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 4)) (v := (t 37)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 37) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 5) - P (t 6)) + (P (t 36) - P (t 37)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 5)) (v := (t 36)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 36) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 6) - P (t 7)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 6) - P (t 7)) + (P (t 35) - P (t 36)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 6)) (v := (t 35)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 35) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 7) - P (t 8)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 7) - P (t 8)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 7)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 8) - P (t 9)) + (P (t 33) - P (t 34)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 8)) (v := (t 33)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 33) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 9) - P (t 10)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 9)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 10) - P (t 11)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 10) - P (t 11)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 10)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 11) - P (t 12)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 11) - P (t 12)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 11)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 12) - P (t 13)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 12)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 13) - P (t 14)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 13)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 14) - P (t 15)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 14) - P (t 15)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 14)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 15) - P (t 16)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 15) - P (t 16)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 15)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 16) - P (t 17)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 16)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 17) - P (t 18)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 17)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 18) - P (t 19)) + (P (t 19) - P (t 20)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 19)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 19) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 18) - P (t 19)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 18)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr35 : (P (t 19) - P (t 20)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 19)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 20) - P (t 21)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 20)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 5) * (T7.windowLev (t 38)) +
      (2 / 5) * (max 0 (t 45 - a)) +
      (1353 / 130) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 5) * (T7.windowLev (t 38)) +
        (2 / 5) * (max 0 (t 45 - a)) +
        (1353 / 130) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (3 / 5) * (θ * (11461 / 2579850) + (1 - θ) * (17357257 / 4127760000)) +
        (2 / 5) * (θ * 0 + (1 - θ) * 0) +
        (1353 / 130) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (8874227 / 89434800) + (1 - θ) * (1781604607 / 17886960000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (2 / 5) * hr1 +
    (3 / 5) * hr2 +
    (2 / 5) * hr3 +
    (1 / 5) * hr4 +
    (2 / 5) * hr5 +
    (2 / 5) * hr6 +
    (2 / 5) * hr7 +
    (3 / 5) * hr8 +
    (3 / 5) * hr9 +
    (2 / 5) * hr10 +
    (3 / 5) * hr11 +
    (2 / 5) * hr12 +
    1 * hr13 +
    1 * hr14 +
    (3 / 5) * hr15 +
    (2 / 5) * hr16 +
    (3 / 5) * hr17 +
    (2 / 5) * hr18 +
    1 * hr19 +
    1 * hr20 +
    (3 / 5) * hr21 +
    (2 / 5) * hr22 +
    (3 / 5) * hr23 +
    (2 / 5) * hr24 +
    1 * hr25 +
    1 * hr26 +
    (3 / 5) * hr27 +
    (2 / 5) * hr28 +
    (3 / 5) * hr29 +
    (2 / 5) * hr30 +
    1 * hr31 +
    1 * hr32 +
    (3 / 5) * hr33 +
    (2 / 5) * hr34 +
    (2 / 5) * hr35 +
    1 * hr36 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell051 : SmallWindowRange (9625697 / 1031940000) (4838647 / 515970000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (73 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (4940119 / 4127760000) + (1 - θ) * (586769 / 2063880000) := by
    have he : 59 / 140 - τ = θ * (4940119 / 4127760000) + (1 - θ) * (586769 / 2063880000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (4940119 / 4127760000)) (y := (586769 / 2063880000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 37) ≤ θ * (2167903 / 412776000) + (1 - θ) * (1058153 / 206388000) := by
    have he : t 37 = θ * (4133503 / 55036800) + (1 - θ) * (2040953 / 27518400) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨4133503, 55036799⟩) (B := ⟨2167903, 412775999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨2040953, 27518399⟩) (B := ⟨1058153, 206387999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 37) ≤ T7.windowLev (t 37) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 20) - P (t 21)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 20)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 20) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 19) - P (t 20)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 19)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 19) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 18) - P (t 19)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 18)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 18) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 37)) +
      (259 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 37)) +
        (259 / 26) * a ≤
        1 * (θ * (4940119 / 4127760000) + (1 - θ) * (586769 / 2063880000)) +
        1 * (θ * (2167903 / 412776000) + (1 - θ) * (1058153 / 206388000)) +
        (259 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (1777386661 / 17886960000) + (1 - θ) * (883869011 / 8943480000) := by rw [hθ]; ring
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
    (1 / 2) * hr20 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell052 : SmallWindowRange (4838647 / 515970000) (1222561 / 128992500) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (73 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (586769 / 2063880000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (586769 / 2063880000) + (1 - θ) * (-794953 / 515970000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (586769 / 2063880000)) (y := (-794953 / 515970000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 37) ≤ θ * (1058153 / 206388000) + (1 - θ) * (251639 / 51597000) := by
    have he : t 37 = θ * (2040953 / 27518400) + (1 - θ) * (497339 / 6879600) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨2040953, 27518399⟩) (B := ⟨1058153, 206387999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨497339, 6879599⟩) (B := ⟨251639, 51596999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 37) ≤ T7.windowLev (t 37) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 36) - P (t 37)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 36)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 36) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 20) - P (t 21)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 20)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 20) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 19) - P (t 20)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 19)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 19) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 18) - P (t 19)) + (P (t 18) - P (t 19)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 18)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 18) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 37)) +
      (259 / 26) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 37)) +
        (259 / 26) * a ≤
        1 * (θ * (586769 / 2063880000) + (1 - θ) * 0) +
        1 * (θ * (1058153 / 206388000) + (1 - θ) * (251639 / 51597000)) +
        (259 / 26) * a := by
          linarith only [hc0, hc1]
      _ = θ * (883869011 / 8943480000) + (1 - θ) * (166499917 / 1676902500) := by rw [hθ]; ring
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
    (1 / 2) * hr20 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell053 : SmallWindowRange (1222561 / 128992500) (4941841 / 515970000) := by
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
  have hr1 : (P (t 41) - P (t 42)) ≤ (P (t 40) - P (t 41)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 40
  have hc2 : T7.windowLev (t 37) ≤ θ * (2413309 / 515970000) + (1 - θ) * (17397383 / 4127760000) := by
    have he : t 37 = θ * (2281592 / 32248125) + (1 - θ) * (34596383 / 515970000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨2281592, 32248124⟩) (B := ⟨2413309, 515969999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨34596383, 515969999⟩) (B := ⟨17397383, 4127759999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 37) ≤ T7.windowLev (t 37) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 44 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 44 - a = θ * (-3634 / 716625) + (1 - θ) * (-109741 / 11466000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-3634 / 716625)) (y := (-109741 / 11466000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 44) ≤ max 0 (t 44 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 40) - P (t 41)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 0)) (v := (t 40)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 40) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 42) - P (t 43)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 0)) (v := (t 42)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 42) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 0) - P (t 1)) + (P (t 43) - P (t 44)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 0)) (v := (t 43)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 43) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 1) - P (t 2)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 39) - P (t 40)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 1)) (v := (t 39)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 39) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 2) - P (t 3)) + (P (t 38) - P (t 39)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 2)) (v := (t 38)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 38) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 3) - P (t 4)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 3) - P (t 4)) + (P (t 37) - P (t 38)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 3)) (v := (t 37)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 37) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 4) - P (t 5)) + (P (t 36) - P (t 37)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 4)) (v := (t 36)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 36) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 5) - P (t 6)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 5) - P (t 6)) + (P (t 35) - P (t 36)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 5)) (v := (t 35)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 35) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 6) - P (t 7)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 6) - P (t 7)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 6)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 7) - P (t 8)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 7) - P (t 8)) + (P (t 33) - P (t 34)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 7)) (v := (t 33)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 33) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 8) - P (t 9)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 8)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 9) - P (t 10)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 9) - P (t 10)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 9)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 10) - P (t 11)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 10) - P (t 11)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 10)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr25 : (P (t 11) - P (t 12)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr26 : (P (t 11) - P (t 12)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 11)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr27 : (P (t 12) - P (t 13)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 12)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr28 : (P (t 13) - P (t 14)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr29 : (P (t 13) - P (t 14)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 13)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 14) - P (t 15)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 14) - P (t 15)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 14)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 15) - P (t 16)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr33 : (P (t 15) - P (t 16)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 15)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 16) - P (t 17)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 16)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr35 : (P (t 17) - P (t 18)) + (P (t 19) - P (t 20)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 19)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 19) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 17) - P (t 18)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 17)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr37 : (P (t 18) - P (t 19)) + (P (t 18) - P (t 19)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 18)) (v := (t 18)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 18) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr38 : (P (t 18) - P (t 19)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 18)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 18) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr39 : (P (t 19) - P (t 20)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 19)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 19) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr40 : (P (t 20) - P (t 21)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (21 / 5000)) (C := (9 / 20))
      (u := (t 20)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inl ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 20) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 4) * (T7.windowLev (t 37)) +
      (1 / 4) * (max 0 (t 44 - a)) +
      (131 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 4) * (T7.windowLev (t 37)) +
        (1 / 4) * (max 0 (t 44 - a)) +
        (131 / 13) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (3 / 4) * (θ * (2413309 / 515970000) + (1 - θ) * (17397383 / 4127760000)) +
        (1 / 4) * (θ * 0 + (1 - θ) * 0) +
        (131 / 13) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (2656606907 / 26830440000) + (1 - θ) * (21394695409 / 214643520000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 4) * hr1 +
    (3 / 4) * hr2 +
    (1 / 4) * hr3 +
    (1 / 2) * hr4 +
    (1 / 4) * hr5 +
    (1 / 4) * hr6 +
    (3 / 4) * hr7 +
    (1 / 4) * hr8 +
    (3 / 4) * hr9 +
    (1 / 4) * hr10 +
    (3 / 4) * hr11 +
    (1 / 4) * hr12 +
    1 * hr13 +
    (3 / 4) * hr14 +
    (1 / 4) * hr15 +
    (3 / 4) * hr16 +
    (1 / 4) * hr17 +
    (3 / 4) * hr18 +
    (1 / 4) * hr19 +
    1 * hr20 +
    (3 / 4) * hr21 +
    (1 / 4) * hr22 +
    (3 / 4) * hr23 +
    (1 / 4) * hr24 +
    (3 / 4) * hr25 +
    (1 / 4) * hr26 +
    1 * hr27 +
    (3 / 4) * hr28 +
    (1 / 4) * hr29 +
    (3 / 4) * hr30 +
    (1 / 4) * hr31 +
    (3 / 4) * hr32 +
    (1 / 4) * hr33 +
    1 * hr34 +
    (3 / 4) * hr35 +
    (1 / 4) * hr36 +
    (3 / 8) * hr37 +
    (1 / 4) * hr38 +
    (1 / 4) * hr39 +
    (1 / 2) * hr40 + hcost

set_option maxHeartbeats 8000000 in
theorem smallWindowCell054 : SmallWindowRange (4941841 / 515970000) (2496719 / 257985000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + (71 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (2937289 / 2063880000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (2937289 / 2063880000) + (1 - θ) * (-363049 / 1031940000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (2937289 / 2063880000)) (y := (-363049 / 1031940000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 36) ≤ θ * (81505607 / 15479100000) + (1 - θ) * (38869513 / 7739550000) := by
    have he : t 36 = θ * (155215607 / 2063880000) + (1 - θ) * (75724513 / 1031940000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨155215607, 2063879999⟩) (B := ⟨81505607, 15479099999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨75724513, 1031939999⟩) (B := ⟨38869513, 7739549999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 36) ≤ T7.windowLev (t 36) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hr2 : (P (t 0) - P (t 1)) + (P (t 35) - P (t 36)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 0)) (v := (t 35)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 35) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr3 : (P (t 1) - P (t 2)) + (P (t 34) - P (t 35)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 1)) (v := (t 34)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 34) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 2) - P (t 3)) + (P (t 33) - P (t 34)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 2)) (v := (t 33)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 33) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 3) - P (t 4)) + (P (t 32) - P (t 33)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 3)) (v := (t 32)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 32) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 4) - P (t 5)) + (P (t 31) - P (t 32)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 4)) (v := (t 31)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 31) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 5) - P (t 6)) + (P (t 30) - P (t 31)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 5)) (v := (t 30)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 30) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 6) - P (t 7)) + (P (t 29) - P (t 30)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 6)) (v := (t 29)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 29) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 7) - P (t 8)) + (P (t 28) - P (t 29)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 7)) (v := (t 28)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 28) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 8) - P (t 9)) + (P (t 27) - P (t 28)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 8)) (v := (t 27)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 27) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 9) - P (t 10)) + (P (t 26) - P (t 27)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 9)) (v := (t 26)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 26) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 10) - P (t 11)) + (P (t 25) - P (t 26)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 10)) (v := (t 25)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 25) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 11) - P (t 12)) + (P (t 24) - P (t 25)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 11)) (v := (t 24)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 24) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 12) - P (t 13)) + (P (t 23) - P (t 24)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 12)) (v := (t 23)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 23) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 13) - P (t 14)) + (P (t 22) - P (t 23)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 13)) (v := (t 22)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 22) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 14) - P (t 15)) + (P (t 21) - P (t 22)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 14)) (v := (t 21)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 21) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 15) - P (t 16)) + (P (t 20) - P (t 21)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 15)) (v := (t 20)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 20) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 16) - P (t 17)) + (P (t 19) - P (t 20)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 16)) (v := (t 19)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 19) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 17) - P (t 18)) + (P (t 18) - P (t 19)) ≤ (7 / 13) * a := by
    have h := leastPair4620_le (u := (t 17)) (v := (t 18)) hP hclass ha hex
      (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 18) ≤ (7 / 13) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      1 * (T7.windowLev (t 36)) +
      (126 / 13) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        1 * (T7.windowLev (t 36)) +
        (126 / 13) * a ≤
        1 * (θ * (2937289 / 2063880000) + (1 - θ) * 0) +
        1 * (θ * (81505607 / 15479100000) + (1 - θ) * (38869513 / 7739550000)) +
        (126 / 13) * a := by
          linarith only [hc0, hc1]
      _ = θ * (817392553 / 8213400000) + (1 - θ) * (9942901489 / 100614150000) := by rw [hθ]; ring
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
    1 * hr19 + hcost

theorem smallWindowBatch10 : SmallWindowRange (95741 / 10319400) (2496719 / 257985000) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell050
      smallWindowCell051)
    (SmallWindowRange.join
      smallWindowCell052
      (SmallWindowRange.join
        smallWindowCell053
        smallWindowCell054)))

end Erdos361.Row5
