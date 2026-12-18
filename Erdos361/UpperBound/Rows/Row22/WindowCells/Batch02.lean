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
theorem windowCell010 : Range (3713 / 912000) (377 / 91200) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (131 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (60779 / 25536000) (851 / 2553600) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-131 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-131 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 76) ≤ rectangleMix θ η (975557 / 191520000) (13819 / 2918400) (975557 / 191520000) (13819 / 2918400) := by
    have he : t 76 = (1 / 4) + 0 * s + (-173 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-173 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨269651, 3647999⟩) (B := ⟨975557, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨25979, 364799⟩) (B := ⟨13819, 2918399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨269651, 3647999⟩) (B := ⟨975557, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨25979, 364799⟩) (B := ⟨13819, 2918399⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 76) ≤ windowLev s (t 76) := by
    exact profile_le_windowLev (t := t 76) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 19)) + (P (t 57) - P (t 76)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 57 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr3 : (P (t 19) - P (t 38)) + (P (t 38) - P (t 57)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 76)) +
      19 * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 76)) +
        19 * a ≤
        1 * (rectangleMix θ η 0 0 (60779 / 25536000) (851 / 2553600)) +
        1 * (rectangleMix θ η (975557 / 191520000) (13819 / 2918400) (975557 / 191520000) (13819 / 2918400)) +
        19 * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (15790427 / 191520000) (48607 / 583680) (32492539 / 383040000) (569351 / 6809600) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    1 * hr2 +
    1 * hr3 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell011 : Range (377 / 91200) (3827 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (21 / 100) + 0 * s + (167 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (7991 / 2553600) (13277 / 25536000) := by
    have he : s - τ = (-21 / 100) + 1 * s + (-167 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-21 / 100) 1 (-167 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr2 : P (t 37) - P (t 38) ≤ P (t 36) - P (t 37) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 36
  have hr3 : P (t 56) - P (t 57) ≤ P (t 55) - P (t 56) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 55
  have hr4 : P (t 57) - P (t 58) ≤ P (t 56) - P (t 57) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 56
  have hc5 : windowLev s (t 74) ≤ rectangleMix θ η (93 / 17024) (110531 / 21280000) (93 / 17024) (110531 / 21280000) := by
    have he : t 74 = (21 / 100) + 0 * s + (-129 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (21 / 100) 0 (-129 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨373, 4863⟩) (B := ⟨93, 17023⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨90799, 1215999⟩) (B := ⟨110531, 21279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨373, 4863⟩) (B := ⟨93, 17023⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨90799, 1215999⟩) (B := ⟨110531, 21279999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr5 : P (t 74) ≤ windowLev s (t 74) := by
    exact profile_le_windowLev (t := t 74) hP h420 hs₁ hs₂ ha.le hex
  have hc6 : windowLev s (t 75) ≤ rectangleMix θ η (4951 / 1008000) (2377 / 512000) (4951 / 1008000) (2377 / 512000) := by
    have he : t 75 = (21 / 100) + 0 * s + (-133 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (21 / 100) 0 (-133 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨1393, 19199⟩) (B := ⟨4951, 1007999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨13531, 191999⟩) (B := ⟨2377, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨1393, 19199⟩) (B := ⟨4951, 1007999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨13531, 191999⟩) (B := ⟨2377, 511999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr6 : P (t 75) ≤ windowLev s (t 75) := by
    exact profile_le_windowLev (t := t 75) hP h420 hs₁ hs₂ ha.le hex
  have hr7 : (P (t 0) - P (t 17)) + (P (t 58) - P (t 75)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 58 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr8 : (P (t 20) - P (t 37)) + (P (t 38) - P (t 55)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 20 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr9 : (P (t 0) - P (t 19)) + (P (t 55) - P (t 74)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 55 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr10 : (P (t 17) - P (t 36)) + (P (t 38) - P (t 57)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 17 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 18) - P (t 37)) + (P (t 37) - P (t 56)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 18 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 19) - P (t 38)) + (P (t 36) - P (t 55)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hcost : 1 * (max 0 (s - τ)) +
      (7 / 9) * (windowLev s (t 74)) +
      (2 / 9) * (windowLev s (t 75)) +
      (167 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        (7 / 9) * (windowLev s (t 74)) +
        (2 / 9) * (windowLev s (t 75)) +
        (167 / 9) * a ≤
        1 * (rectangleMix θ η 0 0 (7991 / 2553600) (13277 / 25536000)) +
        (7 / 9) * (rectangleMix θ η (93 / 17024) (110531 / 21280000) (93 / 17024) (110531 / 21280000)) +
        (2 / 9) * (rectangleMix θ η (4951 / 1008000) (2377 / 512000) (4951 / 1008000) (2377 / 512000)) +
        (167 / 9) * a := by
          linarith only [hc0, hc5, hc6]
      _ = rectangleMix θ η (14141903 / 172368000) (54458909 / 656640000) (29362591 / 344736000) (383602223 / 4596480000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    (2 / 9) * hr1 +
    (1 / 9) * hr2 +
    (2 / 9) * hr3 +
    (2 / 9) * hr4 +
    (7 / 9) * hr5 +
    (2 / 9) * hr6 +
    (2 / 9) * hr7 +
    (2 / 9) * hr8 +
    (7 / 9) * hr9 +
    (2 / 9) * hr10 +
    (2 / 9) * hr11 +
    (1 / 3) * hr12 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell012 : Range (3827 / 912000) (7711 / 1824000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (127 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (63397 / 25536000) (76121 / 51072000) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-127 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-127 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hc1 : windowLev s (t 74) ≤ rectangleMix θ η (944659 / 191520000) (92547 / 19456000) (944659 / 191520000) (92547 / 19456000) := by
    have he : t 74 = (1 / 4) + 0 * s + (-169 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-169 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨265237, 3647999⟩) (B := ⟨944659, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨520841, 7295999⟩) (B := ⟨92547, 19455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨265237, 3647999⟩) (B := ⟨944659, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨520841, 7295999⟩) (B := ⟨92547, 19455999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr1 : P (t 74) ≤ windowLev s (t 74) := by
    exact profile_le_windowLev (t := t 74) hP h420 hs₁ hs₂ ha.le hex
  have hr2 : (P (t 0) - P (t 18)) + (P (t 56) - P (t 74)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 0 56 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr3 : (P (t 18) - P (t 36)) + (P (t 38) - P (t 56)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 18 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr4 : (P (t 20) - P (t 38)) + (P (t 36) - P (t 54)) ≤ 9 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      18 20 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (18 : ℝ) / 2 = 9 by norm_num] using h
  have hr5 : (P (t 0) - P (t 20)) + (P (t 54) - P (t 74)) ≤ 10 * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      20 0 54 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat, show (20 : ℝ) / 2 = 10 by norm_num] using h
  have hcost : 1 * (max 0 (s - τ)) +
      1 * (windowLev s (t 74)) +
      (37 / 2) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      1 * (max 0 (s - τ)) +
        1 * (windowLev s (t 74)) +
        (37 / 2) * a ≤
        1 * (rectangleMix θ η 0 0 (63397 / 25536000) (76121 / 51072000)) +
        1 * (rectangleMix θ η (944659 / 191520000) (92547 / 19456000) (944659 / 191520000) (92547 / 19456000)) +
        (37 / 2) * a := by
          linarith only [hc0, hc1]
      _ = rectangleMix θ η (7906277 / 95760000) (4842553 / 58368000) (32576063 / 383040000) (34506839 / 408576000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    1 * hr0 +
    1 * hr1 +
    (1 / 2) * hr2 +
    (1 / 2) * hr3 +
    (1 / 2) * hr4 +
    (1 / 2) * hr5 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell013 : Range (7711 / 1824000) (971 / 228000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (125 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod hP ha
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (7363 / 2042880) (671 / 255360) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-125 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-125 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : windowShell P s τ ≤ windowMass P a s := by
    exact windowShell_le_windowMass hP ha.le (by unfold τ; linarith only [hs₁, hs₂, ha₁, ha₂])
  have hr2 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr3 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr4 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr5 : P (t 37) - P (t 38) ≤ P (t 36) - P (t 37) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 36
  have hr6 : P (t 54) - P (t 55) ≤ P (t 53) - P (t 54) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 53
  have hr7 : P (t 55) - P (t 56) ≤ P (t 54) - P (t 55) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 54
  have hc8 : windowLev s (t 72) ≤ rectangleMix θ η (3724391 / 663936000) (260089 / 47880000) (3724391 / 663936000) (260089 / 47880000) := by
    have he : t 72 = (1 / 4) + 0 * s + (-163 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-163 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨567107, 7295999⟩) (B := ⟨3724391, 663935999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨69727, 911999⟩) (B := ⟨260089, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨567107, 7295999⟩) (B := ⟨3724391, 663935999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨69727, 911999⟩) (B := ⟨260089, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 72) ≤ windowLev s (t 72) := by
    exact profile_le_windowLev (t := t 72) hP h420 hs₁ hs₂ ha.le hex
  have hc9 : windowLev s (t 73) ≤ rectangleMix θ η (1929841 / 383040000) (232901 / 47880000) (1929841 / 383040000) (232901 / 47880000) := by
    have he : t 73 = (1 / 4) + 0 * s + (-167 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-167 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨536263, 7295999⟩) (B := ⟨1929841, 383039999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨65843, 911999⟩) (B := ⟨232901, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨536263, 7295999⟩) (B := ⟨1929841, 383039999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨65843, 911999⟩) (B := ⟨232901, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 73) ≤ windowLev s (t 73) := by
    exact profile_le_windowLev (t := t 73) hP h420 hs₁ hs₂ ha.le hex
  have hr10 : (P (t 72) - P (t 73)) + (windowMass P a s) ≤ (7 / 13) * a := by
    have h := halfWord_le (q := 13) (u := (t 72)) (v := s)
      hP h420 hs₁ hs₂ ha.le hex hy
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (Or.inr rfl) (by intro _; exact Or.inl (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂]))
    have hb : windowMass P a (t 72) + windowMass P a s ≤ (7 / 13) * a := by
      norm_num at h
      linarith only [h]
    simpa only [t, windowHeight_single, Nat.reduceAdd] using hb
  have hr11 : (P (t 0) - P (t 17)) + (P (t 56) - P (t 73)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 56 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 18) - P (t 35)) + (P (t 38) - P (t 55)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 18 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 20) - P (t 37)) + (P (t 36) - P (t 53)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 20 36 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 0) - P (t 19)) + (P (t 53) - P (t 72)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 53 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 16) - P (t 35)) + (P (t 37) - P (t 56)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 16 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr16 : (P (t 18) - P (t 37)) + (P (t 35) - P (t 54)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 18 35 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr17 : (P (t 19) - P (t 38)) + (P (t 34) - P (t 53)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hsurplus72 : P (t 73) ≤ P (t 72) :=
    profile_monotone hP.toIsProfile (windowHeight_antitone ha.le (by decide : 72 ≤ 73))
  have hcost : (49521584 / 64303557) * (max 0 (s - τ)) +
      (207217669 / 636266346) * (windowLev s (t 72)) +
      (429048677 / 636266346) * (windowLev s (t 73)) +
      (45730167194 / 2507838723) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (49521584 / 64303557) * (max 0 (s - τ)) +
        (207217669 / 636266346) * (windowLev s (t 72)) +
        (429048677 / 636266346) * (windowLev s (t 73)) +
        (45730167194 / 2507838723) * a ≤
        (49521584 / 64303557) * (rectangleMix θ η 0 0 (7363 / 2042880) (671 / 255360)) +
        (207217669 / 636266346) * (rectangleMix θ η (3724391 / 663936000) (260089 / 47880000) (3724391 / 663936000) (260089 / 47880000)) +
        (429048677 / 636266346) * (rectangleMix θ η (1929841 / 383040000) (232901 / 47880000) (1929841 / 383040000) (232901 / 47880000)) +
        (45730167194 / 2507838723) * a := by
          linarith only [hc0, hc8, hc9]
      _ = rectangleMix θ η (11179876812416966297517193 / 135822015760120735368960000) (39005178185710921692317 / 471604221389308108920000) (11556877069294555166769193 / 135822015760120735368960000) (119878579198864646683951 / 1414812664167924326760000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (49521584 / 64303557) * hr0 +
    (14781973 / 64303557) * hr1 +
    (2 / 9) * hr2 +
    (2 / 9) * hr3 +
    (1 / 9) * hr4 +
    (1 / 9) * hr5 +
    (2 / 9) * hr6 +
    (2 / 9) * hr7 +
    (207217669 / 636266346) * hr8 +
    (429048677 / 636266346) * hr9 +
    (14781973 / 64303557) * hr10 +
    (4 / 9) * hr11 +
    (2 / 9) * hr12 +
    (2 / 9) * hr13 +
    (5 / 9) * hr14 +
    (2 / 9) * hr15 +
    (2 / 9) * hr16 +
    (1 / 9) * hr17 +
    (1 / 40914189247192722) * hsurplus72 + hcost

set_option maxHeartbeats 8000000 in
theorem windowCell014 : Range (971 / 228000) (3941 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have ha : 0 < a := by linarith only [ha₁]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let τ : ℝ := (1 / 4) + 0 * s + (125 / 4) * a
  let t := windowHeight τ a
  have h420 := hclass.mono fun _ h => h.1
  have hc0 : max 0 (s - τ) ≤ rectangleMix θ η 0 0 (671 / 255360) (689 / 1021440) := by
    have he : s - τ = (-1 / 4) + 1 * s + (-125 / 4) * a := by
      unfold τ
      ring
    rw [he]
    have h := positivePart_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (-1 / 4) 1 (-125 / 4)
    norm_num [max_def] at h ⊢
    exact h
  have hr0 : windowShell P s τ ≤ max 0 (s - τ) := by
    exact (windowShell_bounds hP).2
  have hr1 : P (t 17) - P (t 18) ≤ P (t 16) - P (t 17) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 16
  have hr2 : P (t 19) - P (t 20) ≤ P (t 18) - P (t 19) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 18
  have hr3 : P (t 20) - P (t 21) ≤ P (t 19) - P (t 20) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 19
  have hr4 : P (t 35) - P (t 36) ≤ P (t 34) - P (t 35) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 34
  have hr5 : P (t 36) - P (t 37) ≤ P (t 35) - P (t 36) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 35
  have hr6 : P (t 54) - P (t 55) ≤ P (t 53) - P (t 54) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 53
  have hr7 : P (t 55) - P (t 56) ≤ P (t 54) - P (t 55) := by
    simpa only [t, Nat.reduceAdd] using windowHeight_mono (τ := τ) hP ha 54
  have hc8 : windowLev s (t 72) ≤ rectangleMix θ η (260089 / 47880000) (975319 / 191520000) (260089 / 47880000) (975319 / 191520000) := by
    have he : t 72 = (1 / 4) + 0 * s + (-163 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-163 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨69727, 911999⟩) (B := ⟨260089, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨269617, 3647999⟩) (B := ⟨975319, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨69727, 911999⟩) (B := ⟨260089, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨269617, 3647999⟩) (B := ⟨975319, 191519999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr8 : P (t 72) ≤ windowLev s (t 72) := by
    exact profile_le_windowLev (t := t 72) hP h420 hs₁ hs₂ ha.le hex
  have hc9 : windowLev s (t 73) ≤ rectangleMix θ η (232901 / 47880000) (132253 / 29184000) (232901 / 47880000) (132253 / 29184000) := by
    have he : t 73 = (1 / 4) + 0 * s + (-167 / 4) * a := by
      norm_num [t, τ, windowHeight]
      ring
    rw [he]
    have h := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-167 / 4)
    norm_num at h ⊢
    refine h.trans (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ ?_ ?_ ?_ ?_)
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨65843, 911999⟩) (B := ⟨232901, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_left_le (t := ⟨253853, 3647999⟩) (B := ⟨132253, 29183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨65843, 911999⟩) (B := ⟨232901, 47879999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
    · simpa [NQ.val, NQ.den] using (windowCost_right_le (t := ⟨253853, 3647999⟩) (B := ⟨132253, 29183999⟩)
        (by norm_num [NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel))
  have hr9 : P (t 73) ≤ windowLev s (t 73) := by
    exact profile_le_windowLev (t := t 73) hP h420 hs₁ hs₂ ha.le hex
  have hr10 : (P (t 21) - P (t 36)) + (P (t 38) - P (t 53)) ≤ (15 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      15 21 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr11 : (P (t 0) - P (t 17)) + (P (t 56) - P (t 73)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 0 56 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr12 : (P (t 18) - P (t 35)) + (P (t 38) - P (t 55)) ≤ (17 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      17 18 38 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr13 : (P (t 0) - P (t 19)) + (P (t 53) - P (t 72)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 0 53 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr14 : (P (t 16) - P (t 35)) + (P (t 37) - P (t 56)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 16 37 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hr15 : (P (t 19) - P (t 38)) + (P (t 34) - P (t 53)) ≤ (19 / 2) * a := by
    have h := windowBlock_prefix_le (C := (21 / 50)) (lo := (1 / 400)) (τ := τ)
      19 19 34 (by decide) hP hclass hs₁ hs₂ ha hex
      (Or.inl (by simp [T7.rampCells])) (by linarith only [ha₁])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
      (by norm_num [t, τ, windowHeight]; linarith only [hs₁, hs₂, ha₁, ha₂])
    simpa only [t, Nat.reduceAdd, Nat.cast_ofNat] using h
  have hShell := (windowShell_bounds (s := s) (τ := τ) hP).1
  have hcost : (958898049 / 793236494) * (max 0 (s - τ)) +
      (5 / 9) * (windowLev s (t 72)) +
      (4 / 9) * (windowLev s (t 73)) +
      (163 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    calc
      (958898049 / 793236494) * (max 0 (s - τ)) +
        (5 / 9) * (windowLev s (t 72)) +
        (4 / 9) * (windowLev s (t 73)) +
        (163 / 9) * a ≤
        (958898049 / 793236494) * (rectangleMix θ η 0 0 (671 / 255360) (689 / 1021440)) +
        (5 / 9) * (rectangleMix θ η (260089 / 47880000) (975319 / 191520000) (260089 / 47880000) (975319 / 191520000)) +
        (4 / 9) * (rectangleMix θ η (232901 / 47880000) (132253 / 29184000) (232901 / 47880000) (132253 / 29184000)) +
        (163 / 9) * a := by
          linarith only [hc0, hc8, hc9]
      _ = rectangleMix θ η (35469379 / 430920000) (114598933 / 1378944000) (58442756178851077 / 683642939988960000) (22948993712334563 / 273457175995584000) := by
        rw [hη]
        unfold rectangleMix
        ring
      _ ≤ _ := rectangleMix_le_ramp hθ₀ hθ₁ hη₀ hη₁ hθ
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop : P s ≤ windowShell P s τ + P (t 0) := profile_le_windowShell_add hP
  apply hex.not_ge
  linear_combination htop +
    (958898049 / 793236494) * hr0 +
    (2 / 9) * hr1 +
    (1 / 9) * hr2 +
    (1 / 18) * hr3 +
    (7 / 18) * hr4 +
    (2 / 9) * hr5 +
    (1 / 9) * hr6 +
    (2 / 9) * hr7 +
    (5 / 9) * hr8 +
    (4 / 9) * hr9 +
    (1 / 18) * hr10 +
    (4 / 9) * hr11 +
    (1 / 3) * hr12 +
    (5 / 9) * hr13 +
    (2 / 9) * hr14 +
    (7 / 18) * hr15 +
    (165661555 / 793236494) * hShell + hcost

theorem windowBatch02 : Range (3713 / 912000) (3941 / 912000) :=
  (Range.join
    (Range.join
      windowCell010
      windowCell011)
    (Range.join
      windowCell012
      (Range.join
        windowCell013
        windowCell014)))

end Erdos361.Row22
