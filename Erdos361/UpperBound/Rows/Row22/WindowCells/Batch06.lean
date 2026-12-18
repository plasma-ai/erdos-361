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
theorem windowCell030 : Range (9 / 1600) (23 / 4000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (93 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (221 / 44800) (227 / 112000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-93 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-93 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 0) - P (t 1) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 0)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 1) - P (t 2) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 1)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 2) - P (t 3) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 2)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr5 : P (t 3) - P (t 4) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 3)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr6 : P (t 4) - P (t 5) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 4)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 5) - P (t 6) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 5)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 9) - P (t 10) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 9)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr10 : P (t 10) - P (t 11) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 10)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr12 : P (t 11) - P (t 12) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 11)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr13 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr14 : P (t 12) - P (t 13) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 12)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr15 : P (t 13) - P (t 14) ≤ P (t 12) - P (t 13) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 12
  have hr16 : P (t 13) - P (t 14) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 13)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 14) - P (t 15) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 14)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 15) - P (t 16) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 15)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr19 : P (t 16) - P (t 17) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 16)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 17) - P (t 18) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 17)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr21 : P (t 18) - P (t 19) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 18)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr23 : P (t 20) - P (t 21) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 20)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr25 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr26 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr27 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr28 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr29 : P (t 27) - P (t 28) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 27)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr30 : P (t 28) - P (t 29) ≤ P (t 27) - P (t 28) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hr31 : P (t 29) - P (t 30) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 29)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr32 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr33 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr34 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr35 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr36 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr37 : P (t 33) - P (t 34) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 33)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr38 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr39 : P (t 34) - P (t 35) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 34)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr40 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr41 : P (t 35) - P (t 36) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 35)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr42 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr43 : P (t 36) - P (t 37) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 36)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr44 : P (t 37) - P (t 38) ≤ P (t 36) - P (t 37) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 36
  have hr45 : P (t 38) - P (t 39) ≤ P (t 37) - P (t 38) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 37
  have hr46 : P (t 38) - P (t 39) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 38)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr47 : P (t 39) - P (t 40) ≤ P (t 38) - P (t 39) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 38
  have hr48 : P (t 39) - P (t 40) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 39)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr49 : P (t 40) - P (t 41) ≤ P (t 39) - P (t 40) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 39
  have hr50 : P (t 40) - P (t 41) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 40)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr51 : P (t 47) - P (t 48) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 47)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr52 : P (t 48) - P (t 49) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 48)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr53 : P (t 49) - P (t 50) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 49)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr54 : P (t 50) - P (t 51) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 50)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr55 : P (t 51) - P (t 52) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 51)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr56 : P (t 52) - P (t 53) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 52)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr57 : P (t 53) - P (t 54) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 53)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc58 : windowLev s (t 53) ≤ rectangleMix θ η (3677 / 582400) (8419 / 1456000) (3677 / 582400) (8419 / 1456000) := by
    have he : t 53 = (1 / 4) + 0 * s + (-119 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-119 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨529, 6399⟩) (B := ⟨3677, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1263, 15999⟩) (B := ⟨8419, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨529, 6399⟩) (B := ⟨3677, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1263, 15999⟩) (B := ⟨8419, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr58 : P (t 53) ≤ windowLev s (t 53) := by
    exact profile_le_windowLev (t := t 53) hP h420 hs₁ hs₂ ha.le hex
  have hc59 : windowLev s (t 54) ≤ rectangleMix θ η (3209 / 582400) (1399 / 280000) (3209 / 582400) (1399 / 280000) := by
    have he : t 54 = (1 / 4) + 0 * s + (-123 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-123 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨493, 6399⟩) (B := ⟨3209, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1171, 15999⟩) (B := ⟨1399, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨493, 6399⟩) (B := ⟨3209, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1171, 15999⟩) (B := ⟨1399, 279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr59 : P (t 54) ≤ windowLev s (t 54) := by
    exact profile_le_windowLev (t := t 54) hP h420 hs₁ hs₂ ha.le hex
  have hc60 : windowLev s (t 56) ≤ rectangleMix θ η (421 / 102400) (987 / 256000) (421 / 102400) (987 / 256000) := by
    have he : t 56 = (1 / 4) + 0 * s + (-131 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-131 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨421, 6399⟩) (B := ⟨421, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨987, 15999⟩) (B := ⟨987, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨421, 6399⟩) (B := ⟨421, 102399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨987, 15999⟩) (B := ⟨987, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr60 : P (t 56) ≤ windowLev s (t 56) := by
    exact profile_le_windowLev (t := t 56) hP h420 hs₁ hs₂ ha.le hex
  have hr61 : (P (t 47) - P (t 48)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 47)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 47) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr62 : (P (t 48) - P (t 49)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 48)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 48) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr63 : (P (t 49) - P (t 50)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 49)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 49) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr64 : (P (t 0) - P (t 6)) + (P (t 50) - P (t 56)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      6 0 50 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr65 : (P (t 0) - P (t 10)) + (P (t 44) - P (t 54)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 44 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr66 : (P (t 0) - P (t 12)) + (P (t 41) - P (t 53)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 41 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr67 : (P (t 6) - P (t 18)) + (P (t 35) - P (t 47)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 6 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr68 : (P (t 9) - P (t 21)) + (P (t 32) - P (t 44)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 9 32 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr69 : (P (t 12) - P (t 24)) + (P (t 29) - P (t 41)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 12 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr70 : (P (t 14) - P (t 26)) + (P (t 27) - P (t 39)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 14 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr71 : (P (t 18) - P (t 30)) + (P (t 23) - P (t 35)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 18 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr72 : (P (t 20) - P (t 32)) + (P (t 21) - P (t 33)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 20 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr73 : (P (t 13) - P (t 28)) + (P (t 26) - P (t 41)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 13 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 68)
  have hsurplus6 : P (t 9) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 9))
  have hsurplus21 : P (t 22) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 22))
  have hsurplus22 : P (t 23) ≤ P (t 22) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 22 ≤ 23))
  have hsurplus23 : P (t 24) ≤ P (t 23) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 23 ≤ 24))
  have hsurplus24 : P (t 25) ≤ P (t 24) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 24 ≤ 25))
  have hsurplus25 : P (t 26) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 26))
  have hsurplus26 : P (t 27) ≤ P (t 26) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 26 ≤ 27))
  have hsurplus28 : P (t 29) ≤ P (t 28) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 28 ≤ 29))
  have hsurplus30 : P (t 31) ≤ P (t 30) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 30 ≤ 31))
  have hsurplus31 : P (t 32) ≤ P (t 31) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 31 ≤ 32))
  have hsurplus37 : P (t 38) ≤ P (t 37) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 37 ≤ 38))
  have hsurplus41 : P (t 47) ≤ P (t 41) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 41 ≤ 47))
  have hsurplus54 : P (t 68) ≤ P (t 54) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 54 ≤ 68))
  have hcost : (18541907 / 25617541) * (max 0 (s - τ)) +
      (397149314 / 815757135) * (windowLev s (t 53)) +
      (390009042 / 926200399) * (windowLev s (t 54)) +
      (7075634 / 76852623) * (windowLev s (t 56)) +
      (7588039675483442987908353400927545649283080662542364049727079862728039910962119785504317557839412061227581839154351 / 561910697145674416228882806846915385013118143855648698470725348697034978525304716278399985381286750461038693412560) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (18541907 / 25617541) * (max 0 (s - τ)) +
        (397149314 / 815757135) * (windowLev s (t 53)) +
        (390009042 / 926200399) * (windowLev s (t 54)) +
        (7075634 / 76852623) * (windowLev s (t 56)) +
        (7588039675483442987908353400927545649283080662542364049727079862728039910962119785504317557839412061227581839154351 / 561910697145674416228882806846915385013118143855648698470725348697034978525304716278399985381286750461038693412560) * a ≤
        (18541907 / 25617541) * (rectangleMix θ η 0 0 (221 / 44800) (227 / 112000)) +
        (397149314 / 815757135) * (rectangleMix θ η (3677 / 582400) (8419 / 1456000) (3677 / 582400) (8419 / 1456000)) +
        (390009042 / 926200399) * (rectangleMix θ η (3209 / 582400) (1399 / 280000) (3209 / 582400) (1399 / 280000)) +
        (7075634 / 76852623) * (rectangleMix θ η (421 / 102400) (987 / 256000) (421 / 102400) (987 / 256000)) +
        (7588039675483442987908353400927545649283080662542364049727079862728039910962119785504317557839412061227581839154351 / 561910697145674416228882806846915385013118143855648698470725348697034978525304716278399985381286750461038693412560) * a := by
          linarith only [hc0, hc58, hc59, hc60]
      _ = rectangleMix θ η (65538423825380033832740671375822225947382355433258578313426987131946760599525613448633778202908793649971251367663020779328477 / 801866056851317744670658761876869748117221023520253143473352841620610732320262824009157475560609827595325289873893056823552000) (4488229984110903121354028687456260098553460588273194222717175051562715213695775818841208438981108294151073802559015346735551937 / 54125958837463947765269466426688707997912419087617087184451316809391224431617740620618129600341163362684457066487781335589760000) (68401500958167297841729263399503339162928538664352186444610198933395092828470471639895807654218946705953060906762946403299557 / 801866056851317744670658761876869748117221023520253143473352841620610732320262824009157475560609827595325289873893056823552000) (4567631792920193352625934029144683369585508357609722386681075074780257422886739781982588432225813851074659823668261700352378857 / 54125958837463947765269466426688707997912419087617087184451316809391224431617740620618129600341163362684457066487781335589760000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (18541907 / 25617541) * hr0 +
    (7075634 / 25617541) * hr1 +
    (242297327 / 3958248852254089265921870) * hr2 +
    (242297327 / 3958248852254089265921870) * hr3 +
    (242297327 / 3958248852254089265921870) * hr4 +
    (242297327 / 3958248852254089265921870) * hr5 +
    (242297327 / 3958248852254089265921870) * hr6 +
    (242297327 / 3958248852254089265921870) * hr7 +
    (729546908437732253 / 29222135917168871504699427569691720) * hr8 +
    (369086917 / 876514165) * hr9 +
    (775419637961501006479720559 / 27065553946114039738032340190120071370996280) * hr10 +
    (390009042 / 926200399) * hr11 +
    (3022811832591825500708665217 / 118939142567210616501141405811231364242654920) * hr12 +
    (324389307 / 770365487) * hr13 +
    (1181110497144301308436714507 / 42583744567515018774547954875275432825146040) * hr14 +
    (64621059 / 613852954) * hr15 +
    (4192559358775872059545455547 / 51497538500147223734303962306087075822075640) * hr16 +
    (23066032767734173306472927543 / 138956388688296802492594226235905974539362360) * hr17 +
    (23066032767734173306472927543 / 138956388688296802492594226235905974539362360) * hr18 +
    (23066032767734173306472927543 / 138956388688296802492594226235905974539362360) * hr19 +
    (23066032767734173306472927543 / 138956388688296802492594226235905974539362360) * hr20 +
    (8141353121335216818039373649 / 149378798955493157759584078964931205352526330) * hr21 +
    (8141353121335216818039373649 / 149378798955493157759584078964931205352526330) * hr22 +
    (8141353121335216818039373649 / 149378798955493157759584078964931205352526330) * hr23 +
    (185073919 / 937605526) * hr24 +
    (142365678 / 832134469) * hr25 +
    (46721572 / 322707533) * hr26 +
    (106893313 / 507704276) * hr27 +
    (64121721 / 609109607) * hr28 +
    (54429259644897612332854475 / 2621174543014471051843660380709727594650887) * hr29 +
    (21706799 / 206198767) * hr30 +
    (391694158411982740103328771034796492 / 5185139948870842986144260202365313541563573208067115) * hr31 +
    (30435378 / 462807161) * hr32 +
    (7289532 / 184743755) * hr33 +
    (12386963 / 941794641) * hr34 +
    (5473122554149130623785860906330720947231769491428928 / 32874914247291076824235626327185734309133149599269405816446888775835) * hr35 +
    (20779457 / 98694847) * hr36 +
    (8141353121335216818039373649 / 149378798955493157759584078964931205352526330) * hr37 +
    (20779457 / 98694847) * hr38 +
    (4196671642023944487335186031228603155191335821 / 8480547279117367618790475301249596903420256514538743525861070) * hr39 +
    (121110042 / 575228557) * hr40 +
    (427660824263842599015830896291938717653929991 / 7718617431807594579981845829058176123688788902957198391328120) * hr41 +
    (142317503 / 675956267) * hr42 +
    (346369818977583057852087481006586631844323 / 6169190343628135269799047980844386093960955003226958281460) * hr43 +
    (184304421 / 875378824) * hr44 +
    (63765051 / 302860751) * hr45 +
    (494704751420543993673687930197744965165026739 / 19303948380512668629679735413529419282748516998408221185754680) * hr46 +
    (193149837 / 917391326) * hr47 +
    (1760502630490199226717325786422687571 / 31373910816102890009273577930106579904566276138372920) * hr48 +
    (42914260 / 407654187) * hr49 +
    (3655169346344815427445212297 / 68398097795188636892068408177006417225632840) * hr50 +
    (242297327 / 3958248852254089265921870) * hr51 +
    (242297327 / 3958248852254089265921870) * hr52 +
    (242297327 / 3958248852254089265921870) * hr53 +
    (242297327 / 3958248852254089265921870) * hr54 +
    (242297327 / 3958248852254089265921870) * hr55 +
    (242297327 / 3958248852254089265921870) * hr56 +
    (242297327 / 3958248852254089265921870) * hr57 +
    (397149314 / 815757135) * hr58 +
    (390009042 / 926200399) * hr59 +
    (7075634 / 76852623) * hr60 +
    (7075634 / 76852623) * hr61 +
    (7075634 / 76852623) * hr62 +
    (7075634 / 76852623) * hr63 +
    (7075634 / 76852623) * hr64 +
    (239274127 / 568232446) * hr65 +
    (397149314 / 815757135) * hr66 +
    (66217499 / 719227208) * hr67 +
    (239274127 / 568232446) * hr68 +
    (150741363 / 881354315) * hr69 +
    (87183866 / 828183173) * hr70 +
    (35592068 / 386586387) * hr71 +
    (185073919 / 937605526) * hr72 +
    (196145865 / 931621367) * hr73 +
    (328337567 / 6451816843804497442369655) * hRemainder +
    (4874894711 / 166695172103515700198064840) * hsurplus6 +
    (155503578775995131128502216932996859 / 18645924443871455471526415387047534158303628414416670) * hsurplus21 +
    (961428207934963406997501816966899577711764 / 158346849415425114850937927733877628998931457646450137099345) * hsurplus22 +
    (424141397503279615832014699942956790907889329 / 1835609670253245082417843553960873820943094365536127053158220) * hsurplus23 +
    (568951854034117716204453648351446599 / 3931118612661798632390248818701343210839090452427052) * hsurplus24 +
    (1145674291609948526434318460 / 7742929887519400432211937523057897607384127) * hsurplus25 +
    (130680410 / 15349119776820284183857557) * hsurplus26 +
    (95664667853831410342768138 / 2621174543014471051843660380709727594650887) * hsurplus28 +
    (1304767372599523433790125906228155498209152 / 191584444870981508655140720296405581084160617135143023423365) * hsurplus30 +
    (307175914856044595559279782115741402690431 / 43318546922457436810276016036943518403614675078972512131285) * hsurplus31 +
    (26307667728299554962849425633593289622187727 / 67720265256542913681208193634230078778896504003247651241810) * hsurplus37 +
    (4874894711 / 166695172103515700198064840) * hsurplus41 +
    (328337567 / 6451816843804497442369655) * hsurplus54 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell031 : Range (23 / 4000) (47 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (91 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (549 / 112000) (461 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-91 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-91 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : windowMass P a s ≤ (1 / 2) * a := by
    have h := window_le_half (t := s) hP hy (by linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr4 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr5 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr6 : P (t 15) - P (t 16) ≤ P (t 14) - P (t 15) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 14
  have hr7 : P (t 16) - P (t 17) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 16)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr9 : P (t 18) - P (t 19) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 18)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr10 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr11 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr12 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr13 : P (t 21) - P (t 22) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 21)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr15 : P (t 22) - P (t 23) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 22)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr16 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr17 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr18 : P (t 29) - P (t 30) ≤ P (t 28) - P (t 29) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 28
  have hr19 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr20 : P (t 30) - P (t 31) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 30)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr21 : P (t 31) - P (t 32) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 31)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr23 : P (t 32) - P (t 33) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 32)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr25 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr26 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr27 : P (t 35) - P (t 36) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 35)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr28 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr29 : P (t 37) - P (t 38) ≤ P (t 36) - P (t 37) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 36
  have hc30 : windowLev s (t 52) ≤ rectangleMix θ η (9017 / 1456000) (2359 / 416000) (9017 / 1456000) (2359 / 416000) := by
    have he : t 52 = (1 / 4) + 0 * s + (-117 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-117 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1309, 15999⟩) (B := ⟨9017, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2501, 31999⟩) (B := ⟨2359, 415999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1309, 15999⟩) (B := ⟨9017, 1455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2501, 31999⟩) (B := ⟨2359, 415999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr30 : P (t 52) ≤ windowLev s (t 52) := by
    exact profile_le_windowLev (t := t 52) hP h420 hs₁ hs₂ ha.le hex
  have hc31 : windowLev s (t 53) ≤ rectangleMix θ η (4519 / 840000) (8191 / 1680000) (4519 / 840000) (8191 / 1680000) := by
    have he : t 53 = (1 / 4) + 0 * s + (-121 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-121 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1217, 15999⟩) (B := ⟨4519, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2313, 31999⟩) (B := ⟨8191, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1217, 15999⟩) (B := ⟨4519, 839999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2313, 31999⟩) (B := ⟨8191, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr31 : P (t 53) ≤ windowLev s (t 53) := by
    exact profile_le_windowLev (t := t 53) hP h420 hs₁ hs₂ ha.le hex
  have hc32 : windowLev s (t 55) ≤ rectangleMix θ η (1033 / 256000) (1937 / 512000) (1033 / 256000) (1937 / 512000) := by
    have he : t 55 = (1 / 4) + 0 * s + (-129 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-129 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1033, 15999⟩) (B := ⟨1033, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1937, 31999⟩) (B := ⟨1937, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1033, 15999⟩) (B := ⟨1033, 255999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1937, 31999⟩) (B := ⟨1937, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr32 : P (t 55) ≤ windowLev s (t 55) := by
    exact profile_le_windowLev (t := t 55) hP h420 hs₁ hs₂ ha.le hex
  have hr33 : (P (t 46) - P (t 47)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 46)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 46) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr34 : (P (t 47) - P (t 48)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 47)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 47) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr35 : (P (t 48) - P (t 49)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 48)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 48) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr36 : (P (t 24) - P (t 25)) + (P (t 24) - P (t 25)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 24)) (v := (t 24))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 24) + windowMass P a (t 24) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr37 : (P (t 0) - P (t 6)) + (P (t 49) - P (t 55)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      6 0 49 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr38 : (P (t 0) - P (t 10)) + (P (t 43) - P (t 53)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 43 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr39 : (P (t 0) - P (t 12)) + (P (t 40) - P (t 52)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 40 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr40 : (P (t 6) - P (t 18)) + (P (t 34) - P (t 46)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 6 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr41 : (P (t 9) - P (t 21)) + (P (t 31) - P (t 43)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 9 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr42 : (P (t 12) - P (t 24)) + (P (t 28) - P (t 40)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 12 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr43 : (P (t 14) - P (t 26)) + (P (t 26) - P (t 38)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 14 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr44 : (P (t 16) - P (t 28)) + (P (t 24) - P (t 36)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 16 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr45 : (P (t 17) - P (t 29)) + (P (t 23) - P (t 35)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 17 23 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr46 : (P (t 19) - P (t 31)) + (P (t 21) - P (t 33)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 19 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr47 : (P (t 0) - P (t 15)) + (P (t 38) - P (t 53)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 0 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr48 : (P (t 13) - P (t 28)) + (P (t 25) - P (t 40)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 13 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hRemainder := profile_nonneg hP.toIsProfile (t 66)
  have hsurplus0 : P (t 6) ≤ P (t 0) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 0 ≤ 6))
  have hsurplus6 : P (t 10) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 10))
  have hsurplus10 : P (t 11) ≤ P (t 10) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 10 ≤ 11))
  have hsurplus11 : P (t 12) ≤ P (t 11) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 11 ≤ 12))
  have hsurplus12 : P (t 14) ≤ P (t 12) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 12 ≤ 14))
  have hsurplus14 : P (t 15) ≤ P (t 14) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 14 ≤ 15))
  have hsurplus15 : P (t 16) ≤ P (t 15) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 15 ≤ 16))
  have hsurplus17 : P (t 18) ≤ P (t 17) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 17 ≤ 18))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus23 : P (t 24) ≤ P (t 23) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 23 ≤ 24))
  have hsurplus24 : P (t 25) ≤ P (t 24) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 24 ≤ 25))
  have hsurplus25 : P (t 28) ≤ P (t 25) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 25 ≤ 28))
  have hsurplus28 : P (t 29) ≤ P (t 28) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 28 ≤ 29))
  have hsurplus29 : P (t 30) ≤ P (t 29) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 29 ≤ 30))
  have hsurplus33 : P (t 34) ≤ P (t 33) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 33 ≤ 34))
  have hsurplus34 : P (t 35) ≤ P (t 34) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 34 ≤ 35))
  have hsurplus36 : P (t 37) ≤ P (t 36) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 36 ≤ 37))
  have hsurplus37 : P (t 38) ≤ P (t 37) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 37 ≤ 38))
  have hsurplus38 : P (t 40) ≤ P (t 38) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 38 ≤ 40))
  have hsurplus40 : P (t 43) ≤ P (t 40) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 40 ≤ 43))
  have hsurplus43 : P (t 46) ≤ P (t 43) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 43 ≤ 46))
  have hsurplus46 : P (t 53) ≤ P (t 46) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 46 ≤ 53))
  have hsurplus53 : P (t 66) ≤ P (t 53) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 53 ≤ 66))
  have hcost : (502612952 / 694860123) * (max 0 (s - τ)) +
      (409341093 / 760182860) * (windowLev s (t 52)) +
      (27493957 / 74448958) * (windowLev s (t 53)) +
      (54205031 / 587757640) * (windowLev s (t 55)) +
      (1667632808874070546706241969791115656621349371635434931525229080955103433221872227220929079427719529182378442044551018657474814677392797 / 125928473587026088197648859336521749352522169707266458455988731916686788016028844636828962867317681774399508614069048028772047516121760) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (502612952 / 694860123) * (max 0 (s - τ)) +
        (409341093 / 760182860) * (windowLev s (t 52)) +
        (27493957 / 74448958) * (windowLev s (t 53)) +
        (54205031 / 587757640) * (windowLev s (t 55)) +
        (1667632808874070546706241969791115656621349371635434931525229080955103433221872227220929079427719529182378442044551018657474814677392797 / 125928473587026088197648859336521749352522169707266458455988731916686788016028844636828962867317681774399508614069048028772047516121760) * a ≤
        (502612952 / 694860123) * (rectangleMix θ η 0 0 (549 / 112000) (461 / 224000)) +
        (409341093 / 760182860) * (rectangleMix θ η (9017 / 1456000) (2359 / 416000) (9017 / 1456000) (2359 / 416000)) +
        (27493957 / 74448958) * (rectangleMix θ η (4519 / 840000) (8191 / 1680000) (4519 / 840000) (8191 / 1680000)) +
        (54205031 / 587757640) * (rectangleMix θ η (1033 / 256000) (1937 / 512000) (1033 / 256000) (1937 / 512000)) +
        (1667632808874070546706241969791115656621349371635434931525229080955103433221872227220929079427719529182378442044551018657474814677392797 / 125928473587026088197648859336521749352522169707266458455988731916686788016028844636828962867317681774399508614069048028772047516121760) * a := by
          linarith only [hc0, hc30, hc31, hc32]
      _ = rectangleMix θ η (24552392454815157279571802824760541584131439812311668635611014227882092315732184042481714469265601732739771138470874481087783416427081465308336221 / 300007796514707666724193780079763698676238406611364891532756798430037573765127512996985750710159797218548303744942872505409054627256103460034560000) (49803595903551369418159811567598762048242932621400921414447962978534630940765207557650768876761752875618903530232823217275971843546234588782945669 / 600015593029415333448387560159527397352476813222729783065513596860075147530255025993971501420319594437096607489885745010818109254512206920069120000) (25616102229191660256296935489243923394324378894795928298365507061629875976054124004065697628261207011448595297937345328753308843200639316102059101 / 300007796514707666724193780079763698676238406611364891532756798430037573765127512996985750710159797218548303744942872505409054627256103460034560000) (50696802107536010351256871965279707429843925184288432715959476997401166946973612516285042531218900477594801412772063765133544196447163858757273989 / 600015593029415333448387560159527397352476813222729783065513596860075147530255025993971501420319594437096607489885745010818109254512206920069120000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (502612952 / 694860123) * hr0 +
    (192247171 / 694860123) * hr1 +
    (1 / 408409346024589720) * hr2 +
    (195804308 / 909065089) * hr3 +
    (179778337 / 834660951) * hr4 +
    (195804308 / 909065089) * hr5 +
    (69956451 / 909065089) * hr6 +
    (274289029 / 234988655589684203444269699) * hr7 +
    (4697789 / 101878417) * hr8 +
    (1766230072428874209 / 23940272244435228176808144655186483) * hr9 +
    (103824415683996702516677807 / 871328278096092369913550389616574294632778) * hr10 +
    (62418719 / 811114308) * hr11 +
    (34676223 / 225304052) * hr12 +
    (4484464476711778079400798647377691 / 73379027916815842427211291707376860460584925786564) * hr13 +
    (133006982 / 960075873) * hr14 +
    (64968723724361604620581561014826511 / 1823832683977924128466179141207039357611252085371262) * hr15 +
    (54452213 / 442099171) * hr16 +
    (95583981 / 621043942) * hr17 +
    (16141078 / 525064283) * hr18 +
    (13370695 / 869889159) * hr19 +
    (461515433069708847894645637 / 11213596144023555992067375802637437567467378) * hr20 +
    (103824415683996702516677807 / 871328278096092369913550389616574294632778) * hr21 +
    (62418719 / 811114308) * hr22 +
    (136217691134466912110496676819406155 / 1170229202438438485522713023458179918038586708769287) * hr23 +
    (137803627 / 895360361) * hr24 +
    (72701071 / 674426712) * hr25 +
    (144434403 / 938442928) * hr26 +
    (19606180189891930371859640201 / 87489678037704948256134800332151274328731504) * hr27 +
    (122122261 / 793472814) * hr28 +
    (69956451 / 909065089) * hr29 +
    (409341093 / 760182860) * hr30 +
    (27493957 / 74448958) * hr31 +
    (54205031 / 587757640) * hr32 +
    (54205031 / 587757640) * hr33 +
    (54205031 / 587757640) * hr34 +
    (54205031 / 587757640) * hr35 +
    (19754017 / 642592073) * hr36 +
    (54205031 / 587757640) * hr37 +
    (209297068 / 971708231) * hr38 +
    (409341093 / 760182860) * hr39 +
    (49868578 / 540736481) * hr40 +
    (195804308 / 909065089) * hr41 +
    (293706462 / 909065089) * hr42 +
    (36787395 / 478042211) * hr43 +
    (36787395 / 478042211) * hr44 +
    (24934289 / 540736481) * hr45 +
    (121519141 / 987430644) * hr46 +
    (122122261 / 793472814) * hr47 +
    (195804308 / 909065089) * hr48 +
    (5091601 / 831600972676574305587080) * hRemainder +
    (1325109523 / 586119278433707575807737240) * hsurplus0 +
    (4845723878625562291 / 158468038033251113162658283865126220) * hsurplus6 +
    (66071269405458950874056549 / 2426278775050628670859340713073402530554180) * hsurplus10 +
    (11401295856430075597 / 45372701773459796127545265487857540) * hsurplus11 +
    (10855883063 / 390043191831910329521660526) * hsurplus12 +
    (2615212158524807089 / 186457109808823554278273170240462986) * hsurplus14 +
    (174713521 / 13822862093510835496721747) * hsurplus15 +
    (1710341808278900023 / 23940272244435228176808144655186483) * hsurplus17 +
    (5955604773815470771131523210648973 / 15498457237676246550616246775273124863668952796036) * hsurplus20 +
    (23819147114497590190578029098111865 / 47685799654067019561515142875696724321525731640297) * hsurplus23 +
    (41815086830029072033396770694378 / 69311409888098634278971689547423149094931775878811) * hsurplus24 +
    (72224029341022807 / 116017499760808036381801123496628078) * hsurplus25 +
    (1772340489771364105218573731 / 60916645327361343123448321157351474692738074) * hsurplus28 +
    (170181395858025186341179157057527673 / 5887858819213293162085210363503375665319522955459974) * hsurplus29 +
    (52888864783064859841159041187 / 141899061537965674461197802362230018593367368) * hsurplus33 +
    (1280206386852488383043948315 / 18590862488235154669872258287852724035525808) * hsurplus34 +
    (2615212158524807089 / 186457109808823554278273170240462986) * hsurplus36 +
    (174713521 / 13822862093510835496721747) * hsurplus37 +
    (10855883063 / 390043191831910329521660526) * hsurplus38 +
    (20645026459972260149 / 148252074545155116779659165301892180) * hsurplus40 +
    (4845723878625562291 / 158468038033251113162658283865126220) * hsurplus43 +
    (1325109523 / 586119278433707575807737240) * hsurplus46 +
    (5091601 / 831600972676574305587080) * hsurplus53 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell032 : Range (47 / 8000) (3 / 500) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (89 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (1119 / 224000) (31 / 14000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-89 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-89 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : windowMass P a s ≤ (1 / 2) * a := by
    have h := window_le_half (t := s) hP hy (by linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 7) - P (t 8) ≤ P (t 6) - P (t 7) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 6
  have hr4 : P (t 9) - P (t 10) ≤ P (t 8) - P (t 9) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 8
  have hr5 : P (t 10) - P (t 11) ≤ P (t 9) - P (t 10) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 9
  have hr6 : P (t 11) - P (t 12) ≤ P (t 10) - P (t 11) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 10
  have hr7 : P (t 12) - P (t 13) ≤ P (t 11) - P (t 12) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 11
  have hr8 : P (t 18) - P (t 19) ≤ P (t 17) - P (t 18) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 17
  have hr9 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr10 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr11 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr12 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr13 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr14 : P (t 29) - P (t 30) ≤ P (t 28) - P (t 29) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 28
  have hr15 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr16 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr17 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr18 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr19 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr20 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr21 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr22 : P (t 40) - P (t 41) ≤ P (t 39) - P (t 40) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 39
  have hr23 : P (t 41) - P (t 42) ≤ P (t 40) - P (t 41) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 40
  have hr24 : P (t 42) - P (t 43) ≤ P (t 41) - P (t 42) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 41
  have hr25 : P (t 43) - P (t 44) ≤ P (t 42) - P (t 43) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 42
  have hr26 : P (t 44) - P (t 45) ≤ P (t 43) - P (t 44) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 43
  have hr27 : P (t 51) - P (t 52) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 51)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr28 : P (t 52) - P (t 53) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 52)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr29 : P (t 53) - P (t 54) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 53)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr30 : P (t 54) - P (t 55) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 54)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr31 : P (t 55) - P (t 56) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 55)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr32 : P (t 56) - P (t 57) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 56)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr33 : P (t 57) - P (t 58) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 57)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr34 : P (t 58) - P (t 59) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 58)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr35 : P (t 59) - P (t 60) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 59)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr36 : P (t 60) - P (t 61) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 60)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr37 : P (t 61) - P (t 62) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 61)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr38 : P (t 62) - P (t 63) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 62)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr39 : P (t 63) - P (t 64) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 63)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr40 : P (t 64) - P (t 65) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 64)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc41 : windowLev s (t 51) ≤ rectangleMix θ η (3547 / 582400) (29 / 5200) (3547 / 582400) (29 / 5200) := by
    have he : t 51 = (1 / 4) + 0 * s + (-115 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-115 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨519, 6399⟩) (B := ⟨3547, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨31, 399⟩) (B := ⟨29, 5199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨519, 6399⟩) (B := ⟨3547, 582399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨31, 399⟩) (B := ⟨29, 5199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr41 : P (t 51) ≤ windowLev s (t 51) := by
    exact profile_le_windowLev (t := t 51) hP h420 hs₁ hs₂ ha.le hex
  have hc42 : windowLev s (t 52) ≤ rectangleMix θ η (8849 / 1680000) (167 / 35000) (8849 / 1680000) (167 / 35000) := by
    have he : t 52 = (1 / 4) + 0 * s + (-119 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-119 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2407, 31999⟩) (B := ⟨8849, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨143, 1999⟩) (B := ⟨167, 34999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2407, 31999⟩) (B := ⟨8849, 1679999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨143, 1999⟩) (B := ⟨167, 34999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr42 : P (t 52) ≤ windowLev s (t 52) := by
    exact profile_le_windowLev (t := t 52) hP h420 hs₁ hs₂ ha.le hex
  have hc43 : windowLev s (t 53) ≤ rectangleMix θ η (3457 / 768000) (131 / 32000) (3457 / 768000) (131 / 32000) := by
    have he : t 53 = (1 / 4) + 0 * s + (-123 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-123 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2219, 31999⟩) (B := ⟨3457, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨131, 1999⟩) (B := ⟨131, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2219, 31999⟩) (B := ⟨3457, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨131, 1999⟩) (B := ⟨131, 31999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr43 : P (t 53) ≤ windowLev s (t 53) := by
    exact profile_le_windowLev (t := t 53) hP h420 hs₁ hs₂ ha.le hex
  have hc44 : windowLev s (t 65) ≤ rectangleMix θ η 0 0 0 0 := by
    have he : t 65 = (1 / 4) + 0 * s + (-171 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-171 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
    · exact (windowLev_of_nonpos (by norm_num)).le
  have hr44 : P (t 65) ≤ windowLev s (t 65) := by
    exact profile_le_windowLev (t := t 65) hP h420 hs₁ hs₂ ha.le hex
  have hr45 : (P (t 45) - P (t 46)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 45)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 45) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr46 : (P (t 51) - P (t 52)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 51)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 51) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr47 : (P (t 0) - P (t 7)) + (P (t 46) - P (t 53)) ≤ (7 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      7 0 46 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr48 : (P (t 0) - P (t 12)) + (P (t 39) - P (t 51)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr49 : (P (t 6) - P (t 18)) + (P (t 33) - P (t 45)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 6 33 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr50 : (P (t 8) - P (t 20)) + (P (t 31) - P (t 43)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 8 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr51 : (P (t 11) - P (t 23)) + (P (t 28) - P (t 40)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 11 28 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr52 : (P (t 12) - P (t 24)) + (P (t 27) - P (t 39)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 12 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr53 : (P (t 15) - P (t 27)) + (P (t 24) - P (t 36)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 15 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr54 : (P (t 17) - P (t 29)) + (P (t 22) - P (t 34)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 17 22 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr55 : (P (t 19) - P (t 31)) + (P (t 20) - P (t 32)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 19 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr56 : (P (t 13) - P (t 27)) + (P (t 25) - P (t 39)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 13 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hr57 : (P (t 0) - P (t 15)) + (P (t 37) - P (t 52)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      15 0 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : (641580179 / 911367482) * (max 0 (s - τ)) +
      (95427326 / 182121809) * (windowLev s (t 51)) +
      (290808563 / 982379322) * (windowLev s (t 52)) +
      (9 / 50) * (windowLev s (t 53)) +
      (367 / 2236408740585418725) * (windowLev s (t 65)) +
      (341145000286387517481847637442288731443 / 26243138508016005121566861197937151650) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (641580179 / 911367482) * (max 0 (s - τ)) +
        (95427326 / 182121809) * (windowLev s (t 51)) +
        (290808563 / 982379322) * (windowLev s (t 52)) +
        (9 / 50) * (windowLev s (t 53)) +
        (367 / 2236408740585418725) * (windowLev s (t 65)) +
        (341145000286387517481847637442288731443 / 26243138508016005121566861197937151650) * a ≤
        (641580179 / 911367482) * (rectangleMix θ η 0 0 (1119 / 224000) (31 / 14000)) +
        (95427326 / 182121809) * (rectangleMix θ η (3547 / 582400) (29 / 5200) (3547 / 582400) (29 / 5200)) +
        (290808563 / 982379322) * (rectangleMix θ η (8849 / 1680000) (167 / 35000) (8849 / 1680000) (167 / 35000)) +
        (9 / 50) * (rectangleMix θ η (3457 / 768000) (131 / 32000) (3457 / 768000) (131 / 32000)) +
        (367 / 2236408740585418725) * (rectangleMix θ η 0 0 0 0) +
        (341145000286387517481847637442288731443 / 26243138508016005121566861197937151650) * a := by
          linarith only [hc0, hc41, hc42, hc43, hc44]
      _ = rectangleMix θ η (2311847474535112794036752836681608589825739 / 28216622523818808706708689160022025454080000) (488311538764318327822569144984456014136821 / 5878463025795585147230976908337921969600000) (344439688664178356790304358685603129214757 / 4030946074831258386672669880003146493440000) (497474901080488142562982335028084291631621 / 5878463025795585147230976908337921969600000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (641580179 / 911367482) * hr0 +
    (269787303 / 911367482) * hr1 +
    (1372 / 11283173137810705225) * hr2 +
    (9 / 100) * hr3 +
    (2 / 75) * hr4 +
    (4 / 75) * hr5 +
    (2 / 25) * hr6 +
    (9 / 50) * hr7 +
    (9 / 200) * hr8 +
    (1 / 20) * hr9 +
    (47 / 600) * hr10 +
    (8 / 75) * hr11 +
    (9 / 50) * hr12 +
    (9 / 50) * hr13 +
    (11 / 150) * hr14 +
    (61 / 600) * hr15 +
    (13 / 100) * hr16 +
    (9 / 50) * hr17 +
    (27 / 200) * hr18 +
    (9 / 50) * hr19 +
    (9 / 50) * hr20 +
    (9 / 50) * hr21 +
    (1 / 10) * hr22 +
    (19 / 150) * hr23 +
    (23 / 150) * hr24 +
    (9 / 50) * hr25 +
    (9 / 100) * hr26 +
    (281 / 4509513327398468525) * hr27 +
    (367 / 2236408740585418725) * hr28 +
    (367 / 2236408740585418725) * hr29 +
    (367 / 2236408740585418725) * hr30 +
    (367 / 2236408740585418725) * hr31 +
    (367 / 2236408740585418725) * hr32 +
    (367 / 2236408740585418725) * hr33 +
    (367 / 2236408740585418725) * hr34 +
    (367 / 2236408740585418725) * hr35 +
    (367 / 2236408740585418725) * hr36 +
    (367 / 2236408740585418725) * hr37 +
    (367 / 2236408740585418725) * hr38 +
    (367 / 2236408740585418725) * hr39 +
    (367 / 2236408740585418725) * hr40 +
    (95427326 / 182121809) * hr41 +
    (290808563 / 982379322) * hr42 +
    (9 / 50) * hr43 +
    (367 / 2236408740585418725) * hr44 +
    (9 / 50) * hr45 +
    (114915401 / 990438949) * hr46 +
    (9 / 50) * hr47 +
    (16 / 25) * hr48 +
    (9 / 100) * hr49 +
    (7 / 60) * hr50 +
    (11 / 150) * hr51 +
    (9 / 25) * hr52 +
    (9 / 50) * hr53 +
    (9 / 200) * hr54 +
    (19 / 200) * hr55 +
    (9 / 50) * hr56 +
    (9 / 50) * hr57 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell033 : Range (3 / 500) (49 / 8000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (87 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (73 / 14000) (559 / 224000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-87 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-87 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr3 : P (t 21) - P (t 22) ≤ P (t 20) - P (t 21) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 20
  have hr4 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr5 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr6 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr7 : P (t 25) - P (t 26) ≤ P (t 24) - P (t 25) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 24
  have hr8 : P (t 27) - P (t 28) ≤ P (t 26) - P (t 27) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 26
  have hr9 : P (t 28) - P (t 29) ≤ P (t 27) - P (t 28) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hr10 : P (t 29) - P (t 30) ≤ P (t 28) - P (t 29) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 28
  have hr11 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr12 : P (t 31) - P (t 32) ≤ P (t 30) - P (t 31) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 30
  have hr13 : P (t 32) - P (t 33) ≤ P (t 31) - P (t 32) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 31
  have hr14 : P (t 33) - P (t 34) ≤ P (t 32) - P (t 33) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 32
  have hr15 : P (t 34) - P (t 35) ≤ P (t 33) - P (t 34) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 33
  have hr16 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr17 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hc18 : windowLev s (t 50) ≤ rectangleMix θ η (1093 / 182000) (16019 / 2912000) (1093 / 182000) (16019 / 2912000) := by
    have he : t 50 = (1 / 4) + 0 * s + (-113 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-113 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨161, 1999⟩) (B := ⟨1093, 181999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2463, 31999⟩) (B := ⟨16019, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨161, 1999⟩) (B := ⟨1093, 181999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2463, 31999⟩) (B := ⟨16019, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr18 : P (t 50) ≤ windowLev s (t 50) := by
    exact profile_le_windowLev (t := t 50) hP h420 hs₁ hs₂ ha.le hex
  have hc19 : windowLev s (t 51) ≤ rectangleMix θ η (181 / 35000) (3601 / 768000) (181 / 35000) (3601 / 768000) := by
    have he : t 51 = (1 / 4) + 0 * s + (-117 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-117 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨149, 1999⟩) (B := ⟨181, 34999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2267, 31999⟩) (B := ⟨3601, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨149, 1999⟩) (B := ⟨181, 34999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2267, 31999⟩) (B := ⟨3601, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr19 : P (t 51) ≤ windowLev s (t 51) := by
    exact profile_le_windowLev (t := t 51) hP h420 hs₁ hs₂ ha.le hex
  have hr20 : (P (t 50) - P (t 51)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 50)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 50) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr21 : (P (t 0) - P (t 12)) + (P (t 38) - P (t 50)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr22 : (P (t 12) - P (t 24)) + (P (t 26) - P (t 38)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 12 26 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr23 : (P (t 14) - P (t 26)) + (P (t 24) - P (t 36)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 14 24 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr24 : (P (t 19) - P (t 31)) + (P (t 19) - P (t 31)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 19 19 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr25 : (P (t 0) - P (t 14)) + (P (t 37) - P (t 51)) ≤ 7 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      14 0 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (14 : ℝ) / 2 = 7 by norm_num] using h
  have hsurplus50 : P (t 51) ≤ P (t 50) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 50 ≤ 51))
  have hcost : (81310703 / 121547505) * (max 0 (s - τ)) +
      (253693901 / 849634047) * (windowLev s (t 50)) +
      (595940146 / 849634047) * (windowLev s (t 51)) +
      (181614909226 / 14221058085) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (81310703 / 121547505) * (max 0 (s - τ)) +
        (253693901 / 849634047) * (windowLev s (t 50)) +
        (595940146 / 849634047) * (windowLev s (t 51)) +
        (181614909226 / 14221058085) * a ≤
        (81310703 / 121547505) * (rectangleMix θ η 0 0 (73 / 14000) (559 / 224000)) +
        (253693901 / 849634047) * (rectangleMix θ η (1093 / 182000) (16019 / 2912000) (1093 / 182000) (16019 / 2912000)) +
        (595940146 / 849634047) * (rectangleMix θ η (181 / 35000) (3601 / 768000) (181 / 35000) (3601 / 768000)) +
        (181614909226 / 14221058085) * a := by
          linarith only [hc0, hc18, hc19]
      _ = rectangleMix θ η (514023583241788116671 / 6265101180271432590000) (100024388303300845357789 / 1202899426612115057280000) (267938631659216638987 / 3132550590135716295000) (102032531946508184289577 / 1202899426612115057280000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (81310703 / 121547505) * hr0 +
    (40236802 / 121547505) * hr1 +
    (2 / 27) * hr2 +
    (4 / 27) * hr3 +
    (2 / 9) * hr4 +
    (8 / 27) * hr5 +
    (10 / 27) * hr6 +
    (5 / 27) * hr7 +
    (2 / 27) * hr8 +
    (4 / 27) * hr9 +
    (2 / 9) * hr10 +
    (8 / 27) * hr11 +
    (10 / 27) * hr12 +
    (10 / 27) * hr13 +
    (10 / 27) * hr14 +
    (10 / 27) * hr15 +
    (10 / 27) * hr16 +
    (10 / 27) * hr17 +
    (253693901 / 849634047) * hr18 +
    (595940146 / 849634047) * hr19 +
    (40236802 / 121547505) * hr20 +
    (17 / 27) * hr21 +
    (17 / 27) * hr22 +
    (10 / 27) * hr23 +
    (1 / 27) * hr24 +
    (10 / 27) * hr25 +
    (14 / 103270898575902735) * hsurplus50 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell034 : Range (49 / 8000) (1 / 160) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (85 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (249 / 44800) (13 / 4480) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-85 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-85 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 0) - P (t 1) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 0)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr3 : P (t 1) - P (t 2) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 1)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr4 : P (t 2) - P (t 3) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 2)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr5 : P (t 3) - P (t 4) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 3)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr6 : P (t 4) - P (t 5) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 4)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr7 : P (t 5) - P (t 6) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 5)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr8 : P (t 19) - P (t 20) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 19)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr9 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr10 : P (t 22) - P (t 23) ≤ P (t 21) - P (t 22) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 21
  have hr11 : P (t 22) - P (t 23) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 22)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr12 : P (t 23) - P (t 24) ≤ P (t 22) - P (t 23) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 22
  have hr13 : P (t 23) - P (t 24) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 23)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr14 : P (t 24) - P (t 25) ≤ P (t 23) - P (t 24) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 23
  have hr15 : P (t 24) - P (t 25) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 24)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr16 : P (t 25) - P (t 26) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 25)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr17 : P (t 26) - P (t 27) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 26)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr18 : P (t 28) - P (t 29) ≤ P (t 27) - P (t 28) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 27
  have hr19 : P (t 28) - P (t 29) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 28)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr20 : P (t 30) - P (t 31) ≤ P (t 29) - P (t 30) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 29
  have hr21 : P (t 43) - P (t 44) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 43)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr22 : P (t 44) - P (t 45) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 44)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr23 : P (t 45) - P (t 46) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 45)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr24 : P (t 46) - P (t 47) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 46)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr25 : P (t 47) - P (t 48) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 47)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hr26 : P (t 48) - P (t 49) ≤ (1 / 2) * a := by
    have h := window_le_half (t := (t 48)) hP hy (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    rw [show a / 2 = (1 / 2 : ℝ) * a by ring] at h
    simpa only [t, windowHeight_single, Nat.reduceAdd] using h
  have hc27 : windowLev s (t 49) ≤ rectangleMix θ η (17293 / 2912000) (61 / 11200) (17293 / 2912000) (61 / 11200) := by
    have he : t 49 = (1 / 4) + 0 * s + (-111 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-111 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2561, 31999⟩) (B := ⟨17293, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨49, 639⟩) (B := ⟨61, 11199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2561, 31999⟩) (B := ⟨17293, 2911999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨49, 639⟩) (B := ⟨61, 11199⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr27 : P (t 49) ≤ windowLev s (t 49) := by
    exact profile_le_windowLev (t := t 49) hP h420 hs₁ hs₂ ha.le hex
  have hc28 : windowLev s (t 51) ≤ rectangleMix θ η (3307 / 768000) (41 / 10240) (3307 / 768000) (41 / 10240) := by
    have he : t 51 = (1 / 4) + 0 * s + (-119 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-119 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨2169, 31999⟩) (B := ⟨3307, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨41, 639⟩) (B := ⟨41, 10239⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨2169, 31999⟩) (B := ⟨3307, 767999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨41, 639⟩) (B := ⟨41, 10239⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr28 : P (t 51) ≤ windowLev s (t 51) := by
    exact profile_le_windowLev (t := t 51) hP h420 hs₁ hs₂ ha.le hex
  have hr29 : (P (t 43) - P (t 44)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 43)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 43) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr30 : (P (t 44) - P (t 45)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 44)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 44) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr31 : (P (t 18) - P (t 19)) + (P (t 24) - P (t 25)) ≤ (6 / 11) * a := by
    have h := halfWord_le (q := 11) (u := (t 18)) (v := (t 24))
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inl rfl) (by intro hq; norm_num at hq)
    have hb : windowMass P a (t 18) + windowMass P a (t 24) ≤ (6 / 11) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr32 : (P (t 0) - P (t 6)) + (P (t 45) - P (t 51)) ≤ 3 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      6 0 45 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (6 : ℝ) / 2 = 3 by norm_num] using h
  have hr33 : (P (t 21) - P (t 29)) + (P (t 21) - P (t 29)) ≤ 4 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      8 21 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (8 : ℝ) / 2 = 4 by norm_num] using h
  have hr34 : (P (t 0) - P (t 10)) + (P (t 39) - P (t 49)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 0 39 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr35 : (P (t 10) - P (t 20)) + (P (t 29) - P (t 39)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 10 29 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr36 : (P (t 18) - P (t 28)) + (P (t 21) - P (t 31)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 18 21 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr37 : (P (t 19) - P (t 29)) + (P (t 20) - P (t 30)) ≤ 5 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      10 19 20 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] using h
  have hr38 : (P (t 0) - P (t 12)) + (P (t 37) - P (t 49)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 0 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr39 : (P (t 6) - P (t 18)) + (P (t 31) - P (t 43)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 6 31 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr40 : (P (t 10) - P (t 22)) + (P (t 27) - P (t 39)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 10 27 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hr41 : (P (t 12) - P (t 24)) + (P (t 25) - P (t 37)) ≤ 6 * a := by
    have h := windowBlock_prefix_le (C := (43 / 100)) (lo := (1 / 200)) (τ := τ)
      12 12 25 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (12 : ℝ) / 2 = 6 by norm_num] using h
  have hsurplus6 : P (t 10) ≤ P (t 6) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 6 ≤ 10))
  have hsurplus10 : P (t 12) ≤ P (t 10) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 10 ≤ 12))
  have hsurplus12 : P (t 18) ≤ P (t 12) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 12 ≤ 18))
  have hsurplus18 : P (t 19) ≤ P (t 18) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 18 ≤ 19))
  have hsurplus20 : P (t 21) ≤ P (t 20) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 20 ≤ 21))
  have hsurplus21 : P (t 22) ≤ P (t 21) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 21 ≤ 22))
  have hsurplus27 : P (t 28) ≤ P (t 27) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 27 ≤ 28))
  have hsurplus29 : P (t 30) ≤ P (t 29) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 29 ≤ 30))
  have hsurplus30 : P (t 31) ≤ P (t 30) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 30 ≤ 31))
  have hsurplus31 : P (t 37) ≤ P (t 31) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 31 ≤ 37))
  have hsurplus37 : P (t 39) ≤ P (t 37) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 37 ≤ 39))
  have hsurplus39 : P (t 43) ≤ P (t 39) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 39 ≤ 43))
  have hcost : (387654743 / 618847777) * (max 0 (s - τ)) +
      (503251260 / 618847777) * (windowLev s (t 49)) +
      (115596517 / 618847777) * (windowLev s (t 51)) +
      (1655723077057846466333318218922302222542743321400840996471962841536066 / 132901416052849509959708781647412173111284448012453362343338298662161) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (387654743 / 618847777) * (max 0 (s - τ)) +
        (503251260 / 618847777) * (windowLev s (t 49)) +
        (115596517 / 618847777) * (windowLev s (t 51)) +
        (1655723077057846466333318218922302222542743321400840996471962841536066 / 132901416052849509959708781647412173111284448012453362343338298662161) * a ≤
        (387654743 / 618847777) * (rectangleMix θ η 0 0 (249 / 44800) (13 / 4480)) +
        (503251260 / 618847777) * (rectangleMix θ η (17293 / 2912000) (61 / 11200) (17293 / 2912000) (61 / 11200)) +
        (115596517 / 618847777) * (rectangleMix θ η (3307 / 768000) (41 / 10240) (3307 / 768000) (41 / 10240)) +
        (1655723077057846466333318218922302222542743321400840996471962841536066 / 132901416052849509959708781647412173111284448012453362343338298662161) * a := by
          linarith only [hc0, hc27, hc28]
      _ = rectangleMix θ η (19514906849797238190312385892752103095091462144387223545534667908906845979 / 238159337566706321847798136712162614215421730838316425319262231202592512000) (791081738874237439866206339109561868651737044522224887664794489933662987 / 9526373502668252873911925468486504568616869233532657012770489248103700480) (20344089513681417213489234449355275636700129459060114599690913430755388019 / 238159337566706321847798136712162614215421730838316425319262231202592512000) (808398003340894993763875465592840973938343751495313375542756243803592379 / 9526373502668252873911925468486504568616869233532657012770489248103700480) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (387654743 / 618847777) * hr0 +
    (231193034 / 618847777) * hr1 +
    (853442247 / 32788356791308560892779799) * hr2 +
    (853442247 / 32788356791308560892779799) * hr3 +
    (853442247 / 32788356791308560892779799) * hr4 +
    (853442247 / 32788356791308560892779799) * hr5 +
    (853442247 / 32788356791308560892779799) * hr6 +
    (853442247 / 32788356791308560892779799) * hr7 +
    (31640430241069883926340213 / 220875034559112338958622765081307299004904) * hr8 +
    (82488235 / 526733252) * hr9 +
    (3627064 / 240284833) * hr10 +
    (95194677546332795 / 9269289582874021276207415954530344) * hr11 +
    (3627064 / 240284833) * hr12 +
    (20303614177909464508049015221736593 / 171864867588556201704274702765676655457661789141496) * hr13 +
    (1164778 / 77163923) * hr14 +
    (16429429236506259070862753 / 1199030591678091308597696784856112000501406) * hr15 +
    (95194677546332795 / 9269289582874021276207415954530344) * hr16 +
    (95194677546332795 / 9269289582874021276207415954530344) * hr17 +
    (3627064 / 240284833) * hr18 +
    (27090829455311076981063061 / 742423233149841287463981938665286433824184) * hr19 +
    (75258859 / 480569666) * hr20 +
    (853442247 / 32788356791308560892779799) * hr21 +
    (853442247 / 32788356791308560892779799) * hr22 +
    (853442247 / 32788356791308560892779799) * hr23 +
    (853442247 / 32788356791308560892779799) * hr24 +
    (853442247 / 32788356791308560892779799) * hr25 +
    (853442247 / 32788356791308560892779799) * hr26 +
    (503251260 / 618847777) * hr27 +
    (115596517 / 618847777) * hr28 +
    (115596517 / 618847777) * hr29 +
    (115596517 / 618847777) * hr30 +
    (75258859 / 480569666) * hr31 +
    (115596517 / 618847777) * hr32 +
    (31317598 / 442624723) * hr33 +
    (154144782 / 240284833) * hr34 +
    (150517718 / 240284833) * hr35 +
    (2395921 / 79362189) * hr36 +
    (288297964 / 920471411) * hr37 +
    (37859547 / 220500439) * hr38 +
    (22955055 / 122890249) * hr39 +
    (2395921 / 158724378) * hr40 +
    (147663803 / 860019096) * hr41 +
    (1755023 / 6511083145386737139310063) * hsurplus6 +
    (27375918787370005 / 1033467622357793421886489098815814) * hsurplus10 +
    (35508928725093665 / 671806591675628430567104199263016) * hsurplus12 +
    (346150999 / 1822240026208611638414328) * hsurplus18 +
    (19583256285215383 / 919221707843342484120180673581288) * hsurplus20 +
    (35524813972514380125192713 / 2227269699449523862391945815995859301472552) * hsurplus21 +
    (35524813972514380125192713 / 2227269699449523862391945815995859301472552) * hsurplus27 +
    (38026439858215997 / 1677319848104917735162258296776808) * hsurplus29 +
    (346150999 / 1822240026208611638414328) * hsurplus30 +
    (35508928725093665 / 671806591675628430567104199263016) * hsurplus31 +
    (27375918787370005 / 1033467622357793421886489098815814) * hsurplus37 +
    (1755023 / 6511083145386737139310063) * hsurplus39 + hcost

theorem windowBatch06 : Range (9 / 1600) (1 / 160) :=
  (Range.join
    (Range.join
      windowCell030
      windowCell031)
    (Range.join
      windowCell032
      (Range.join
        windowCell033
        windowCell034)))

end Erdos361.Row22
