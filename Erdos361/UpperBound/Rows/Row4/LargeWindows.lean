module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three reversed windows at the lower end of the large scales

At least scales `[1/10, 1/9]`, three reversed windows through
`v = min(23/60, (1 + 5a)/4)` and a unit-width charge above `v` bound the
prefix at `23/60`. On `[23/180, 2/15]`, two windows and the repeated-slot triple
give the same bound.
-/

@[expose] public section

namespace Erdos361.Row4

open Shared

/-- Three reversed windows close the range `[1/10, 1/9]` on multiples of `420`. -/
theorem largeWindows : ScaledPrefixBound 420 (23 / 60) (1 / 12) (1 / 10) (1 / 9) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hc _ ha ha' hH => ?_
  have hcap := A2.windowPairCap_least hP (hc.mono fun _ hn => hn.1) hH (by linarith)
  let v : ℝ := min (23 / 60) ((1 + 5 * a) / 4)
  have hvs : v ≤ 23 / 60 := min_le_left _ _
  have hvb : v ≤ (1 + 5 * a) / 4 := min_le_right _ _
  have hv₂ : 2 * a ≤ v := le_min (by linarith) (by linarith)
  have hv₄ : v ≤ 4 * a := by linarith
  have htel := windowTelescoping hP v 3 (by push_cast; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, sub_zero] at htel
  have h₀₂ := hcap v (v - 2 * a) (by linarith) (by linarith) (by linarith)
  have h₁₁ := hcap (v - a) (v - a) (by linarith) (by linarith) (by linarith)
  have hshell := profile_sub_le hP.toIsProfile hvs
  have hupper : 3 * a / 4 + (23 / 60 - v) ≤ 1 / 12 := by
    rcases min_choice (23 / 60 : ℝ) ((1 + 5 * a) / 4) with h | h
    · rw [show v = 23 / 60 from h]
      linarith
    · rw [show v = (1 + 5 * a) / 4 from h]
      linarith
  linarith

/-- The repeated-slot triple and a short pair close `[23/180, 2/15]` on multiples of `420`. -/
theorem largeTwoWindows : ScaledPrefixBound 420 (23 / 60) (1 / 12) (23 / 180) (2 / 15) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hc _ ha ha' hH => ?_
  have h420 := hc.mono fun _ hn => hn.1
  have hcap := A2.windowPairCap_least hP h420 hH (by linarith)
  have hpair := hcap (23 / 60 - a) (23 / 60 - a) (by linarith) (by linarith) (by linarith)
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (23 / 60 - a - a)
    (by linarith)
  rw [windowMass, hz, sub_zero] at hpair
  have hrep := A5.repeated_le hP h420 (by linarith) (σ := 23 / 60)
    (by linarith) (by linarith) (by linarith)
  rcases le_total 0 (5 * (23 / 60 : ℝ) - 1 - 7 * a) with h | h
  · rw [max_eq_right h] at hrep
    linarith
  · rw [max_eq_left h] at hrep
    linarith

end Erdos361.Row4
