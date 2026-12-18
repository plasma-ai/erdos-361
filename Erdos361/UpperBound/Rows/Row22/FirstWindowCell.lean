module

public import Erdos361.UpperBound.Rows.Row22.Assembly
import Erdos361.Certificates.Row22Windows.Cost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row22.WindowInterpolation
import Erdos361.UpperBound.Rows.Row22.WindowRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first window cell of the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared Certificates Certificates.Row22Windows

private theorem lev87_left :
    windowLev (91 / 240) (22 / 285) ≤ 41 / 7410 ∧
      windowLev (91 / 240) (270371 / 3648000) ≤ 980597 / 191520000 := by
  constructor
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 91 / 240) (t := ⟨22, 284⟩)
      (C₁₁ := ⟨29, 119⟩) (C₁₃ := ⟨7, 29⟩) (B := ⟨41, 7409⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 91 / 240) (t := ⟨270371, 3647999⟩)
      (C₁₁ := ⟨29, 119⟩) (C₁₃ := ⟨7, 29⟩) (B := ⟨980597, 191519999⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)

private theorem lev87_right :
    windowLev (27 / 70) (22 / 285) ≤ 41 / 7410 ∧
      windowLev (27 / 70) (270371 / 3648000) ≤ 980597 / 191520000 := by
  constructor
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 27 / 70) (t := ⟨22, 284⟩)
      (C₁₁ := ⟨8, 34⟩) (C₁₃ := ⟨1, 4⟩) (B := ⟨41, 7409⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 27 / 70) (t := ⟨270371, 3647999⟩)
      (C₁₁ := ⟨8, 34⟩) (C₁₃ := ⟨1, 4⟩) (B := ⟨980597, 191519999⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)

private theorem lev88_left :
    windowLev (91 / 240) (7 / 95) ≤ 101 / 19950 ∧
      windowLev (91 / 240) (85781 / 1216000) ≤ 135743 / 29184000 := by
  constructor
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 91 / 240) (t := ⟨7, 94⟩)
      (C₁₁ := ⟨29, 119⟩) (C₁₃ := ⟨7, 29⟩) (B := ⟨101, 19949⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 91 / 240) (t := ⟨85781, 1215999⟩)
      (C₁₁ := ⟨29, 119⟩) (C₁₃ := ⟨7, 29⟩) (B := ⟨135743, 29183999⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)

private theorem lev88_right :
    windowLev (27 / 70) (7 / 95) ≤ 101 / 19950 ∧
      windowLev (27 / 70) (85781 / 1216000) ≤ 135743 / 29184000 := by
  constructor
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 27 / 70) (t := ⟨7, 94⟩)
      (C₁₁ := ⟨8, 34⟩) (C₁₃ := ⟨1, 4⟩) (B := ⟨101, 19949⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)
  · simpa [NQ.val, NQ.den] using windowCost_le (s := 27 / 70) (t := ⟨85781, 1215999⟩)
      (C₁₁ := ⟨8, 34⟩) (C₁₃ := ⟨1, 4⟩) (B := ⟨135743, 29183999⟩)
      (by norm_num [NQ.val, NQ.den]) (by norm_num [NQ.val, NQ.den])
      (by norm_num [ceilingThirteen, NQ.val, NQ.den]) (by decide +kernel) (by decide +kernel)

private theorem firstCell_cost {s a : ℝ} (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70)
    (ha₁ : 1 / 285 ≤ a) (ha₂ : a ≤ 3257 / 912000) :
    max 0 (s - (1 / 4 + 151 / 4 * a)) +
      (4 / 9) * windowLev s (1 / 4 - (197 / 4) * a) +
      (5 / 9) * windowLev s (1 / 4 - (201 / 4) * a) + (197 / 9) * a ≤
      (4 * s - 3 / 5) / 11 := by
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := T7Windows.exists_mix hs₁ hs₂
  obtain ⟨η, hη₀, hη₁, hη⟩ := T7Windows.exists_mix ha₁ ha₂
  let q := rectangleMix θ η 0 0 (13 / 3990) (22951 / 25536000)
  let u := rectangleMix θ η (41 / 7410) (980597 / 191520000) (41 / 7410) (980597 / 191520000)
  let v := rectangleMix θ η (101 / 19950) (135743 / 29184000) (101 / 19950) (135743 / 29184000)
  have hq : max 0 (s - (1 / 4 + 151 / 4 * a)) ≤ q := by
    have he : s - (1 / 4 + 151 / 4 * a) =
        rectangleMix θ η (91 / 240 - 109 / 285) (91 / 240 - 1403807 / 3648000)
          (13 / 3990) (22951 / 25536000) := by
      rw [hθ, hη, rectangleMix]
      ring
    rw [he]
    have hm := max_zero_rectangleMix (x₀₀ := 91 / 240 - 109 / 285)
      (x₀₁ := 91 / 240 - 1403807 / 3648000) (x₁₀ := 13 / 3990) (x₁₁ := 22951 / 25536000)
      hθ₀ hθ₁ hη₀ hη₁
    norm_num [q, rectangleMix, max_def] at hm ⊢
    exact hm
  have hu : windowLev s (1 / 4 - (197 / 4) * a) ≤ u := by
    have hc := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-197 / 4)
    have hm := rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ lev87_left.1 lev87_left.2
      lev87_right.1 lev87_right.2
    have hsimp : (1 / 4 : ℝ) + 0 * s + (-197 / 4) * a = 1 / 4 - (197 / 4) * a := by ring
    rw [hsimp] at hc
    norm_num at hc
    exact hc.trans hm
  have hv : windowLev s (1 / 4 - (201 / 4) * a) ≤ v := by
    have hc := windowLev_rectangleMix hθ₀ hθ₁ hη₀ hη₁ hθ hη (1 / 4) 0 (-201 / 4)
    have hm := rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ lev88_left.1 lev88_left.2
      lev88_right.1 lev88_right.2
    have hsimp : (1 / 4 : ℝ) + 0 * s + (-201 / 4) * a = 1 / 4 - (201 / 4) * a := by ring
    rw [hsimp] at hc
    norm_num at hc
    exact hc.trans hm
  have hsum : q + (4 / 9) * u + (5 / 9) * v + (197 / 9) * a =
      rectangleMix θ η (7663 / 93366) (2289896723 / 27578880000)
        (19918 / 233415) (2314683803 / 27578880000) := by
    rw [hη]
    unfold q u v rectangleMix
    ring
  have hR : rectangleMix θ η (1 / 12) (1 / 12) (3 / 35) (3 / 35) = (4 * s - 3 / 5) / 11 := by
    rw [hθ, rectangleMix]
    ring
  have hcap : q + (4 / 9) * u + (5 / 9) * v + (197 / 9) * a ≤ (4 * s - 3 / 5) / 11 := by
    rw [hsum, ← hR]
    exact rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hq, hu, hv, hcap]

/-- The first of the moving window cells gives the ramp bound at its least scales. -/
theorem firstWindowCell : Range (1 / 285) (3257 / 912000) := by
  intro U S P a s hP hclass hs₁ hs₂ ha₁ ha₂
  by_contra! hex
  have h420 := hclass.mono fun _ h => h.1
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  let τ : ℝ := 1 / 4 + 151 / 4 * a
  let t (i : ℕ) : ℝ := τ - (i : ℝ) * a
  have ht (i k : ℕ) : t (i + k) = t i - (k : ℝ) * a := by
    dsimp only [t]
    push_cast
    ring
  have hmono (i : ℕ) : P (t (i + 1)) - P (t (i + 2)) ≤ P (t i) - P (t (i + 1)) := by
    have hi : t (i + 1) = t i - a := by simpa using ht i 1
    have hi' : t (i + 2) = t (i + 1) - a := by simpa only [Nat.cast_one, one_mul] using ht (i + 1) 1
    have h := (windowMassBounds U S P _ a hP.toIsProfile hy).1
      (show t (i + 1) ≤ t i by rw [hi]; linarith)
    simpa only [windowMass, ← hi, ← hi'] using h
  have hblock (k i j : ℕ) (hk : 0 < k) (hi : 0 ≤ t i) (hj : 0 ≤ t j)
      (hbud : 2 * (t i + t j) ≤ 1 + (k : ℝ) * a)
      (hC : t i + t j - 3 * ((k : ℝ) * a) / 2 ≤ 21 / 50) :
      (P (t i) - P (t (i + k))) + (P (t j) - P (t (j + k))) ≤ (k : ℝ) * a / 2 := by
    have h := windowBlock_pair_le k hk hP hclass hs₁ hs₂ ha hex
      (C := 21 / 50) (lo := 1 / 400) (Or.inl (by simp [T7.rampCells]))
      (by linarith) hi hj hbud hC
    simpa only [sum_windowMass_range, ht] using h
  have hB₁ := hblock 21 0 67 (by decide) (by norm_num [t, τ]; linarith)
    (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith)
  have hB₂ := hblock 21 21 46 (by decide) (by norm_num [t, τ]; linarith)
    (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith)
  have hB₃ := hblock 21 24 43 (by decide) (by norm_num [t, τ]; linarith)
    (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith)
  have hB₄ := hblock 23 0 64 (by decide) (by norm_num [t, τ]; linarith)
    (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith)
  have hB₅ := hblock 23 21 43 (by decide) (by norm_num [t, τ]; linarith)
    (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith)
  have hB₆ := hblock 23 23 41 (by decide) (by norm_num [t, τ]; linarith)
    (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith) (by norm_num [t, τ]; linarith)
  have hL₁ := profile_le_windowLev (t := t 87) hP h420 hs₁ hs₂ ha.le hex
  have hL₂ := profile_le_windowLev (t := t 88) hP h420 hs₁ hs₂ ha.le hex
  have hlinear : P (t 0) ≤ (4 / 9) * windowLev s (t 87) +
      (5 / 9) * windowLev s (t 88) + (197 / 9) * a := by
    linear_combination (1 / 12) * hmono 21 + (1 / 6) * hmono 22 + (7 / 36) * hmono 41 +
      (2 / 9) * hmono 43 + (7 / 36) * hmono 44 + (1 / 12) * hmono 64 + (1 / 6) * hmono 65 +
      (4 / 9) * hL₁ + (5 / 9) * hL₂ + (5 / 9) * hB₁ + (7 / 18) * hB₂ + (1 / 6) * hB₃ +
      (4 / 9) * hB₄ + (1 / 4) * hB₅ + (7 / 36) * hB₆
  have htop : t 0 = τ := by simp [t]
  have h₈₇ : t 87 = 1 / 4 - (197 / 4) * a := by norm_num [t, τ]; ring
  have h₈₈ : t 88 = 1 / 4 - (201 / 4) * a := by norm_num [t, τ]; ring
  rw [htop, h₈₇, h₈₈] at hlinear
  have hshell := (windowShell_bounds (s := s) (τ := τ) hP).2
  unfold windowShell at hshell
  have hps := profile_monotone hP.toIsProfile (le_max_left s τ)
  dsimp only [τ] at hshell hps hlinear
  exact hex.not_ge (by linarith only [hps, hshell, hlinear, firstCell_cost hs₁ hs₂ ha₁ ha₂])

end Erdos361.Row22
