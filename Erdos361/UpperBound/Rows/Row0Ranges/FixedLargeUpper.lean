module

public import Erdos361.UpperBound.Rows.Row0Ranges.FixedMiddleUpper
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorG38
import Erdos361.UpperBound.Rows.Row25.HighDonorRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Three windows in the first FixedLarge interval -/

@[expose] public section

open Filter

namespace Erdos361.Row0Ranges

open Certificates.Row25High

private def threeWindowCell (l u : ℚ) : Cell :=
  ⟨7 / 30, 7 / 30, l * (30 / 7), u * (30 / 7), 3, .empty⟩

private def bottomCap (u : ℚ) : ℚ :=
  (1 / 30 - 67 * u / 256 - (7 / 30 + u - 1 / 8) / 16) * 4 / 3

/-- The four-full mixed word pays for one quarter of the bottom mass. The
physical sixfold cap pays for the middle slot and the donor pays the balance. -/
private theorem three_window_cell (l u : ℚ) (hl : 7 / 120 ≤ l) (hu : u ≤ 1 / 16)
    (hcheck : donorOK (threeWindowCell l u) 2 (bottomCap u) = true) : Range l u := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hlo hhi hex
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hl' hu'
  have hdiv := hS.mono fun _ hn => hn.1
  have hc : (threeWindowCell l u).Contains (7 / 30) a := by
    dsimp [Cell.Contains, threeWindowCell]
    push_cast
    refine ⟨by norm_num, by norm_num, ?_, ?_, by linarith⟩ <;> linarith
  have hp := Row25.high_donor_row hP
    (hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn) hc (by linarith)
    (by dsimp [threeWindowCell]; push_cast; linarith)
    (by dsimp [threeWindowCell]; push_cast; linarith) (by norm_num; linarith) hcheck
  push_cast [bottomCap] at hp
  norm_num at hp
  have hm := fixedMiddle_physical_six hP hdiv hex (by linarith) (by linarith)
  rw [max_eq_right (by linarith)] at hm
  have hmix := g38_strict_mixed hP hdiv hex (by linarith) (by linarith)
    (t := 7 / 30 - 2 * a) (by linarith) (by linarith) (by linarith)
  have hpwin : windowMass P a (7 / 30 - 2 * a) = P (7 / 30 - 2 * a) := by
    rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      (7 / 30 - 2 * a - a) (by linarith), sub_zero]
  rw [hpwin] at hmix
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      P (7 / 30 - 2 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring]
    ring
  linarith only [hp, hm, hmix, hsum, hhi, hex]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The five donor cells meet at their rational endpoints. -/
theorem fixedLarge_three_windows_scaled : Range (7 / 120) (1 / 16) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (113 / 1920) with h | h
  · refine ⟨_, _, hlo, h, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      three_window_cell (7 / 120) (113 / 1920) (by norm_num) (by norm_num) (by decide +kernel)
  rcases le_or_gt a (19 / 320) with h' | h'
  · refine ⟨_, _, h.le, h', ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      three_window_cell (113 / 1920) (19 / 320) (by norm_num) (by norm_num) (by decide +kernel)
  rcases le_or_gt a (29 / 480) with h | h
  · refine ⟨_, _, h'.le, h, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      three_window_cell (19 / 320) (29 / 480) (by norm_num) (by norm_num) (by decide +kernel)
  rcases le_or_gt a (59 / 960) with h' | h'
  · refine ⟨_, _, h.le, h', ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      three_window_cell (29 / 480) (59 / 960) (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨_, _, h'.le, hhi, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    three_window_cell (59 / 960) (1 / 16) (by norm_num) (by norm_num) (by decide +kernel)

end Erdos361.Row0Ranges
