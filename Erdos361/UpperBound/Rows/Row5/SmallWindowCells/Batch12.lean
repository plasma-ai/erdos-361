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
theorem smallWindowCell060 : SmallWindowRange (21 / 2000) (43 / 4000) := by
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
  have hr1 : (P (t 1) - P (t 2)) ≤ (P (t 0) - P (t 1)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 0
  have hr2 : (P (t 35) - P (t 36)) ≤ (P (t 34) - P (t 35)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hc3 : T7.windowLev (t 34) ≤ θ * (451 / 112000) + (1 - θ) * (783 / 224000) := by
    have he : t 34 = θ * (451 / 7000) + (1 - θ) * (783 / 14000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨451, 6999⟩) (B := ⟨451, 111999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨783, 13999⟩) (B := ⟨783, 223999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr3 : P (t 34) ≤ T7.windowLev (t 34) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc4 : max 0 (t 39 - a) ≤ θ * (1 / 700) + (1 - θ) * 0 := by
    have he : t 39 - a = θ * (1 / 700) + (1 - θ) * (-3 / 350) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (1 / 700)) (y := (-3 / 350)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr4 : P (t 39) ≤ max 0 (t 39 - a) := by
    exact windowPrefix_le_site hP
  have hr5 : (P (t 0) - P (t 1)) + (P (t 36) - P (t 37)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 36)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 36) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 0) - P (t 1)) + (P (t 37) - P (t 38)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 37)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 37) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 0) - P (t 1)) + (P (t 38) - P (t 39)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 38)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 38) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 33) - P (t 34)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 33)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 33) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 3) - P (t 4)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 4) - P (t 5)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 5) - P (t 6)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 6) - P (t 7)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 7) - P (t 8)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 8) - P (t 9)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 9) - P (t 10)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 10) - P (t 11)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 11) - P (t 12)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 12) - P (t 13)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 13) - P (t 14)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 14) - P (t 15)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 14)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 15) - P (t 16)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 15)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 16) - P (t 17)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 16)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 17) - P (t 18)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 17)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 5) * (T7.windowLev (t 34)) +
      (2 / 5) * (max 0 (t 39 - a)) +
      9 * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 5) * (T7.windowLev (t 34)) +
        (2 / 5) * (max 0 (t 39 - a)) +
        9 * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (3 / 5) * (θ * (451 / 112000) + (1 - θ) * (783 / 224000)) +
        (2 / 5) * (θ * (1 / 700) + (1 - θ) * 0) +
        9 * a := by
          linarith only [hc0, hc3, hc4]
      _ = θ * (7799 / 80000) + (1 - θ) * (110709 / 1120000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 5) * hr1 +
    (2 / 5) * hr2 +
    (3 / 5) * hr3 +
    (2 / 5) * hr4 +
    (2 / 5) * hr5 +
    (2 / 5) * hr6 +
    (2 / 5) * hr7 +
    (4 / 5) * hr8 +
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
theorem smallWindowCell061 : SmallWindowRange (43 / 4000) (11 / 1000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (71 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (69 / 112000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (69 / 112000) + (1 - θ) * (-107 / 28000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (69 / 112000)) (y := (-107 / 28000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : (P (t 34) - P (t 35)) ≤ (P (t 33) - P (t 34)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hc2 : T7.windowLev (t 33) ≤ θ * (1057 / 256000) + (1 - θ) * (249 / 64000) := by
    have he : t 33 = θ * (1057 / 16000) + (1 - θ) * (249 / 4000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1057, 15999⟩) (B := ⟨1057, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨249, 3999⟩) (B := ⟨249, 63999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 33) ≤ T7.windowLev (t 33) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 38 - a) ≤ θ * (1 / 640) + (1 - θ) * 0 := by
    have he : t 38 - a = θ * (1 / 640) + (1 - θ) * (-3 / 800) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (1 / 640)) (y := (-3 / 800)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 38) ≤ max 0 (t 38 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 35) - P (t 36)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 35)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 35) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 0) - P (t 1)) + (P (t 37) - P (t 38)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 37)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 37) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 1) - P (t 2)) + (P (t 33) - P (t 34)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 33)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 33) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 36) - P (t 37)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 36)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 36) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 3) - P (t 4)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 4) - P (t 5)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 5) - P (t 6)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 6) - P (t 7)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 7) - P (t 8)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 8) - P (t 9)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 9) - P (t 10)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 10) - P (t 11)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 11) - P (t 12)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 12) - P (t 13)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 13) - P (t 14)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 14) - P (t 15)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 14)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 15) - P (t 16)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 15)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 16) - P (t 17)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 16)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr24 : (P (t 17) - P (t 18)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 17)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 17) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 5) * (T7.windowLev (t 33)) +
      (2 / 5) * (max 0 (t 38 - a)) +
      (35 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 5) * (T7.windowLev (t 33)) +
        (2 / 5) * (max 0 (t 38 - a)) +
        (35 / 4) * a ≤
        1 * (θ * (69 / 112000) + (1 - θ) * 0) +
        (3 / 5) * (θ * (1057 / 256000) + (1 - θ) * (249 / 64000)) +
        (2 / 5) * (θ * (1 / 640) + (1 - θ) * 0) +
        (35 / 4) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (876117 / 8960000) + (1 - θ) * (31547 / 320000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 5) * hr1 +
    (3 / 5) * hr2 +
    (2 / 5) * hr3 +
    (1 / 5) * hr4 +
    (2 / 5) * hr5 +
    (2 / 5) * hr6 +
    (3 / 5) * hr7 +
    (2 / 5) * hr8 +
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
theorem smallWindowCell062 : SmallWindowRange (11 / 1000) (9 / 800) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (69 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (47 / 28000) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (47 / 28000) + (1 - θ) * (-59 / 22400) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (47 / 28000)) (y := (-59 / 22400)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : T7.windowLev (t 32) ≤ θ * (413 / 96000) + (1 - θ) * (41 / 10240) := by
    have he : t 32 = θ * (271 / 4000) + (1 - θ) * (41 / 640) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨271, 3999⟩) (B := ⟨413, 95999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨41, 639⟩) (B := ⟨41, 10239⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr1 : P (t 32) ≤ T7.windowLev (t 32) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc2 : max 0 (t 37 - a) ≤ θ * (7 / 4000) + (1 - θ) * 0 := by
    have he : t 37 - a = θ * (7 / 4000) + (1 - θ) * (-11 / 3200) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (7 / 4000)) (y := (-11 / 3200)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr2 : P (t 37) ≤ max 0 (t 37 - a) := by
    exact windowPrefix_le_site hP
  have hr3 : (P (t 0) - P (t 1)) + (P (t 33) - P (t 34)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 33)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 33) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr4 : (P (t 0) - P (t 1)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 36) - P (t 37)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 36)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 36) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 1) - P (t 2)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 35) - P (t 36)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 35)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 35) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 3) - P (t 4)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 4) - P (t 5)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 5) - P (t 6)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 6) - P (t 7)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 7) - P (t 8)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 8) - P (t 9)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 9) - P (t 10)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 10) - P (t 11)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 11) - P (t 12)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 12) - P (t 13)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 13) - P (t 14)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 14) - P (t 15)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 14)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 15) - P (t 16)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 15)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 16) - P (t 17)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 16)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 5) * (T7.windowLev (t 32)) +
      (2 / 5) * (max 0 (t 37 - a)) +
      (17 / 2) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 5) * (T7.windowLev (t 32)) +
        (2 / 5) * (max 0 (t 37 - a)) +
        (17 / 2) * a ≤
        1 * (θ * (47 / 28000) + (1 - θ) * 0) +
        (3 / 5) * (θ * (413 / 96000) + (1 - θ) * (41 / 10240)) +
        (2 / 5) * (θ * (7 / 4000) + (1 - θ) * 0) +
        (17 / 2) * a := by
          linarith only [hc0, hc1, hc2]
      _ = θ * (4411 / 44800) + (1 - θ) * (5019 / 51200) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (3 / 5) * hr1 +
    (2 / 5) * hr2 +
    (2 / 5) * hr3 +
    (1 / 5) * hr4 +
    (2 / 5) * hr5 +
    (2 / 5) * hr6 +
    (1 / 5) * hr7 +
    (2 / 5) * hr8 +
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
theorem smallWindowCell063 : SmallWindowRange (9 / 800) (23 / 2000) := by
  intro U S P a hP hclass ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (23 / 100) + (67 / 4) * a
  let t := windowHeight τ a
  have hc0 : max 0 (59 / 140 - τ) ≤ θ * (67 / 22400) + (1 - θ) * 0 := by
    have he : 59 / 140 - τ = θ * (67 / 22400) + (1 - θ) * (-67 / 56000) := by
      simp only [τ]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (67 / 22400)) (y := (-67 / 56000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P (59 / 140) τ ≤ max 0 (59 / 140 - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : (P (t 33) - P (t 34)) ≤ (P (t 32) - P (t 33)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hc2 : T7.windowLev (t 31) ≤ θ * (349 / 76800) + (1 - θ) * (529 / 128000) := by
    have he : t 31 = θ * (223 / 3200) + (1 - θ) * (529 / 8000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨223, 3199⟩) (B := ⟨349, 76799⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨529, 7999⟩) (B := ⟨529, 127999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr2 : P (t 31) ≤ T7.windowLev (t 31) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc3 : max 0 (t 36 - a) ≤ θ * (7 / 3200) + (1 - θ) * 0 := by
    have he : t 36 - a = θ * (7 / 3200) + (1 - θ) * (-23 / 8000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (7 / 3200)) (y := (-23 / 8000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr3 : P (t 36) ≤ max 0 (t 36 - a) := by
    exact windowPrefix_le_site hP
  have hr4 : (P (t 0) - P (t 1)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr5 : (P (t 0) - P (t 1)) + (P (t 34) - P (t 35)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 34)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 34) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr6 : (P (t 1) - P (t 2)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr7 : (P (t 1) - P (t 2)) + (P (t 33) - P (t 34)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 33)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 33) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 35) - P (t 36)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 35)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 35) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 3) - P (t 4)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 4) - P (t 5)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 5) - P (t 6)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 6) - P (t 7)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 7) - P (t 8)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 8) - P (t 9)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 9) - P (t 10)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 10) - P (t 11)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 11) - P (t 12)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 12) - P (t 13)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 13) - P (t 14)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 14) - P (t 15)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 14)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 15) - P (t 16)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 15)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 16) - P (t 17)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 16)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 5) * (T7.windowLev (t 31)) +
      (2 / 5) * (max 0 (t 36 - a)) +
      (33 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 5) * (T7.windowLev (t 31)) +
        (2 / 5) * (max 0 (t 36 - a)) +
        (33 / 4) * a ≤
        1 * (θ * (67 / 22400) + (1 - θ) * 0) +
        (3 / 5) * (θ * (349 / 76800) + (1 - θ) * (529 / 128000)) +
        (2 / 5) * (θ * (7 / 3200) + (1 - θ) * 0) +
        (33 / 4) * a := by
          linarith only [hc0, hc2, hc3]
      _ = θ * (89067 / 896000) + (1 - θ) * (62307 / 640000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (1 / 5) * hr1 +
    (3 / 5) * hr2 +
    (2 / 5) * hr3 +
    (3 / 5) * hr4 +
    (2 / 5) * hr5 +
    (2 / 5) * hr6 +
    (1 / 5) * hr7 +
    (2 / 5) * hr8 +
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
theorem smallWindowCell064 : SmallWindowRange (23 / 2000) (47 / 4000) := by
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
  have hr1 : (P (t 32) - P (t 33)) ≤ (P (t 31) - P (t 32)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr2 : (P (t 33) - P (t 34)) ≤ (P (t 32) - P (t 33)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr3 : (P (t 34) - P (t 35)) ≤ (P (t 33) - P (t 34)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr4 : (P (t 35) - P (t 36)) ≤ (P (t 34) - P (t 35)) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hc5 : T7.windowLev (t 31) ≤ θ * (909 / 224000) + (1 - θ) * (1601 / 448000) := by
    have he : t 31 = θ * (909 / 14000) + (1 - θ) * (1601 / 28000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    apply windowLev_affine_le hθ₀ hθ₁
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨909, 13999⟩) (B := ⟨909, 223999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
    · simpa [NQ.val, NQ.den] using windowLev_corner_le (t := ⟨1601, 27999⟩) (B := ⟨1601, 447999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  have hr5 : P (t 31) ≤ T7.windowLev (t 31) := by
    exact Row5.profile_le_windowLev hP hclass hex
  have hc6 : max 0 (t 36 - a) ≤ θ * 0 + (1 - θ) * 0 := by
    have he : t 36 - a = θ * (-57 / 14000) + (1 - θ) * (-373 / 28000) := by
      simp only [t, τ, windowHeight]
      rw [hθ]
      norm_num
      ring
    rw [he]
    have h := positivePart_mix (x := (-57 / 14000)) (y := (-373 / 28000)) hθ₀ hθ₁
    norm_num [max_def] at h ⊢
    exact h
  have hr6 : P (t 36) ≤ max 0 (t 36 - a) := by
    exact windowPrefix_le_site hP
  have hr7 : (P (t 0) - P (t 1)) + (P (t 32) - P (t 33)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 0)) (v := (t 32)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 0) + windowMass P a (t 32) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr8 : (P (t 1) - P (t 2)) + (P (t 31) - P (t 32)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 1)) (v := (t 31)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 1) + windowMass P a (t 31) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr9 : (P (t 2) - P (t 3)) + (P (t 30) - P (t 31)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 2)) (v := (t 30)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 2) + windowMass P a (t 30) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr10 : (P (t 3) - P (t 4)) + (P (t 29) - P (t 30)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 3)) (v := (t 29)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 3) + windowMass P a (t 29) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 4) - P (t 5)) + (P (t 28) - P (t 29)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 4)) (v := (t 28)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 4) + windowMass P a (t 28) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr12 : (P (t 5) - P (t 6)) + (P (t 27) - P (t 28)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 5)) (v := (t 27)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 5) + windowMass P a (t 27) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr13 : (P (t 6) - P (t 7)) + (P (t 26) - P (t 27)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 6)) (v := (t 26)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 6) + windowMass P a (t 26) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr14 : (P (t 7) - P (t 8)) + (P (t 25) - P (t 26)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 7)) (v := (t 25)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 7) + windowMass P a (t 25) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr15 : (P (t 8) - P (t 9)) + (P (t 24) - P (t 25)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 8)) (v := (t 24)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 8) + windowMass P a (t 24) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr16 : (P (t 9) - P (t 10)) + (P (t 23) - P (t 24)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 9)) (v := (t 23)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 9) + windowMass P a (t 23) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr17 : (P (t 10) - P (t 11)) + (P (t 22) - P (t 23)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 10)) (v := (t 22)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 10) + windowMass P a (t 22) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr18 : (P (t 11) - P (t 12)) + (P (t 21) - P (t 22)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 11)) (v := (t 21)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 11) + windowMass P a (t 21) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr19 : (P (t 12) - P (t 13)) + (P (t 20) - P (t 21)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 12)) (v := (t 20)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 12) + windowMass P a (t 20) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr20 : (P (t 13) - P (t 14)) + (P (t 19) - P (t 20)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 13)) (v := (t 19)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 13) + windowMass P a (t 19) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 14) - P (t 15)) + (P (t 18) - P (t 19)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 14)) (v := (t 18)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 14) + windowMass P a (t 18) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr22 : (P (t 15) - P (t 16)) + (P (t 17) - P (t 18)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 15)) (v := (t 17)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 15) + windowMass P a (t 17) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr23 : (P (t 16) - P (t 17)) + (P (t 16) - P (t 17)) ≤ (1 / 2) * a := by
    have h := truncatedPairCap4620 (lo := (1 / 100)) (C := (23 / 50))
      (u := (t 16)) (v := (t 16)) hP hclass (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
      (Or.inr ⟨rfl, rfl⟩) hex (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂]) (by norm_num [t, τ, windowHeight]; linarith only [ha₁, ha₂])
    have hb : windowMass P a (t 16) + windowMass P a (t 16) ≤ (1 / 2) * a := by
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hcost : 1 * (max 0 (59 / 140 - τ)) +
      (3 / 5) * (T7.windowLev (t 31)) +
      (2 / 5) * (max 0 (t 36 - a)) +
      (33 / 4) * a ≤ 1 / 10 := by
    calc
      1 * (max 0 (59 / 140 - τ)) +
        (3 / 5) * (T7.windowLev (t 31)) +
        (2 / 5) * (max 0 (t 36 - a)) +
        (33 / 4) * a ≤
        1 * (θ * 0 + (1 - θ) * 0) +
        (3 / 5) * (θ * (909 / 224000) + (1 - θ) * (1601 / 448000)) +
        (2 / 5) * (θ * 0 + (1 - θ) * 0) +
        (33 / 4) * a := by
          linarith only [hc0, hc5, hc6]
      _ = θ * (108987 / 1120000) + (1 - θ) * (221943 / 2240000) := by rw [hθ]; ring
      _ ≤ θ * (1 / 10 : ℝ) + (1 - θ) * (1 / 10 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by norm_num) hθ₀)
          (mul_le_mul_of_nonneg_left (by norm_num) (sub_nonneg.mpr hθ₁))
      _ = _ := by ring
  have htop : P (59 / 140) ≤ windowShell P (59 / 140) τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (3 / 5) * hr1 +
    (6 / 5) * hr2 +
    (4 / 5) * hr3 +
    (2 / 5) * hr4 +
    (3 / 5) * hr5 +
    (2 / 5) * hr6 +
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

theorem smallWindowBatch12 : SmallWindowRange (21 / 2000) (47 / 4000) :=
  (SmallWindowRange.join
    (SmallWindowRange.join
      smallWindowCell060
      smallWindowCell061)
    (SmallWindowRange.join
      smallWindowCell062
      (SmallWindowRange.join
        smallWindowCell063
        smallWindowCell064)))

end Erdos361.Row5
