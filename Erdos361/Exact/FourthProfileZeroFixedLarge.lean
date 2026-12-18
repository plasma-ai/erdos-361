module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.Exact.FourthProfileZeroFixedLargeSix
import Erdos361.Exact.FourthProfileZeroMixed
import all Erdos361.UpperBound.Rows.Row0Ranges.FixedLargeLower
import all Erdos361.UpperBound.Rows.Row0Ranges.FixedLargeUpper
import Erdos361.UpperBound.Rows.Row25.HighDonorRows
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four and three windows at the fourth join

The comparison for each cell uses its right endpoint as an upper
bound on the scale. On the half-open cell this leaves a strict
saving in at least one window.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row0Ranges Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The bottom donor either permits three mixed words, permits the
top word alone, or pays for the bottom mass by packing. -/
private theorem fixed_large_four_cell (H : FourthZeroData U S P a) (l u B₁ B₂ : ℚ) (h : ℕ)
    (hlo : 1 / 18 < l) (hhi : u ≤ 7 / 120) (hc : fourChecks l u B₁ B₂ h)
    (hl : (l : ℝ) ≤ a) (hu : a < u) : False := by
  have hP := H.hP
  have hl' := (Rat.cast_lt (K := ℝ)).mpr hlo
  have hu' := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hl' hu'
  have hdiv := H.hd
  have h4620 := hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn
  have ha : 0 < a := by linarith
  have hpt : (fourCell l u).Contains (7 / 30) a := by
    dsimp [Cell.Contains, fourCell]
    push_cast
    refine ⟨by norm_num, by norm_num, ?_, ?_, by linarith⟩ <;> linarith
  have hz₀ : 0 < ((fourCell l u).zLo : ℝ) := by dsimp [fourCell]; push_cast; linarith
  have hz₁ : 0 < ((fourCell l u).zHi : ℝ) := by dsimp [fourCell]; push_cast; linarith
  obtain ⟨hc₁, hc₂, hc₃, hc₅, hc₇⟩ := hc
  have hm₁ := Row25.high_pure_row hP h4620 ha hpt hz₀ hz₁ hc₁
  have hm₂ := Row25.high_pure_row hP h4620 ha hpt hz₀ hz₁ hc₂
  have hp₃ := Row25.high_donor_row hP h4620 hpt ha hz₀ hz₁
    (by norm_num; linarith) hc₃
  norm_num at hm₁ hm₂
  push_cast at hp₃
  norm_num at hp₃
  have h₅ := (Rat.cast_le (K := ℝ)).mpr hc₅
  have h₇ := (Rat.cast_le (K := ℝ)).mpr hc₇
  push_cast at h₅ h₇
  have hmix := fourth_zero_strict_mixed H (by linarith)
    (t := 7 / 30 - 2 * a) (by linarith) (by linarith) (by linarith)
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      windowMass P a (7 / 30 - 2 * a) + P (7 / 30 - 3 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring,
      show 7 / 30 - 2 * a - a = 7 / 30 - 3 * a by ring]
    ring
  have hhard (hp : 7 * P (7 / 30 - 3 * a) ≤ 7 / 30 - 4 * a) : False := by
    linarith only [hsum, hmix, hm₁, hm₂, hp, h₇, hu, hl, H.hm]
  rcases Row25.high_donor hP ha (t := 7 / 30 - 3 * a) (W := 7 / 30 - 4 * a)
      (by linarith) (by linarith) with hlow | ⟨w, d, k, r, hp, hdk, D⟩
  · apply hhard
    linarith
  have hd := D.step_pos
  have hk := D.parameter_pos
  have hd₇ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hdD : d ∣ 4620 := by interval_cases d <;> decide
  have hpack := D.packing.trans D.span_le
  have hpk : (k : ℝ) * P (7 / 30 - 3 * a) ≤ 7 / 30 - 4 * a := by
    have hdk' : (k : ℝ) ≤ d * (k : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left k hd)
    linarith only [mul_le_mul_of_nonneg_right hdk' hp.le, hpack]
  by_cases hk₆ : 6 < k
  · apply hhard
    have hk' : (7 : ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
    linarith only [hpk, mul_le_mul_of_nonneg_right hk' hp.le]
  have htop := exterior_donor_word hP hdiv ha D (by linarith) hp hdD
    (v := 7 / 30) (u := 7 / 30 - a) (b := 3) (c := 2) (h := 3) (j := 2)
    (by norm_num; linarith) (by norm_num; linarith) (by decide)
    (by norm_num; linarith) (by omega)
  norm_num at htop
  by_cases hk₄ : 4 < k
  · have hk' : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    linarith only [hpk, mul_le_mul_of_nonneg_right hk' hp.le, htop, hm₁, hm₂,
      h₅, hsum, H.hm, hl, hu]
  · have hm := exterior_donor_word hP hdiv ha D (by linarith) hp hdD
      (v := 7 / 30 - a) (u := 7 / 30 - 2 * a) (b := 2) (c := 1) (h := 1) (j := 7)
      (by norm_num; linarith) (by norm_num; linarith) (by decide)
      (by norm_num; linarith) (by omega)
    have hm' := exterior_donor_word hP hdiv ha D (by linarith) hp hdD
      (v := 7 / 30 - a) (u := 7 / 30 - 2 * a) (b := 2) (c := 1) (h := 3) (j := 4)
      (by norm_num; linarith) (by norm_num; linarith) (by decide)
      (by norm_num; linarith) (by omega)
    norm_num at hm hm'
    linarith only [htop, hm, hm', hp₃, hu, hsum, H.hm]

/-- The five-slot comparison pays for one quarter of the bottom
mass, with a strict saving at the actual scale. -/
private theorem fixed_large_three_cell (H : FourthZeroData U S P a) (l u : ℚ)
    (hl : 7 / 120 ≤ l) (hu : u ≤ 1 / 16)
    (hcheck : donorOK (threeWindowCell l u) 2 (bottomCap u) = true)
    (hlo : (l : ℝ) ≤ a) (hhi : a < u) : False := by
  have hP := H.hP
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hl' hu'
  have hdiv := H.hd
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
  have hm := fourth_zero_physical_six H (by linarith) (by linarith)
  rw [max_eq_right (by linarith)] at hm
  have hmix := fourth_zero_strict_mixed H (by linarith)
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
  linarith only [hp, hm, hmix, hsum, hhi, H.hm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The nine half-open cells exclude the entire range up to one sixteenth. -/
theorem fourth_profile_zero_fixed_large (D : FourthZeroData U S P a)
    (ha : 7 / 125 ≤ a) (hu : a < 1 / 16) : False := by
  rcases lt_or_ge a (14091 / 250000) with h | h
  · exact fixed_large_four_cell D (7 / 125) (14091 / 250000) (231 / 20000) (749 / 100000) 8
      (by norm_num) (by norm_num) (by unfold fourChecks; decide +kernel)
      (by push_cast; exact ha) (by push_cast; exact h)
  rcases lt_or_ge a (57 / 1000) with h' | h'
  · exact fixed_large_four_cell D (14091 / 250000) (57 / 1000) (227219 / 20250000) (969 / 128000) 8
      (by norm_num) (by norm_num) (by unfold fourChecks; decide +kernel)
      (by push_cast; exact h) (by push_cast; exact h')
  rcases lt_or_ge a (11 / 190) with h | h
  · exact fixed_large_four_cell D (57 / 1000) (11 / 190) (8161 / 769500) (187 / 24320) 8
      (by norm_num) (by norm_num) (by unfold fourChecks; decide +kernel)
      (by push_cast; exact h') (by push_cast; exact h)
  rcases lt_or_ge a (7 / 120) with h' | h'
  · exact fixed_large_four_cell D (11 / 190) (7 / 120) (17 / 1620) (7 / 960) 9
      (by norm_num) (by norm_num) (by unfold fourChecks; decide +kernel)
      (by push_cast; exact h) (by push_cast; exact h')
  rcases lt_or_ge a (113 / 1920) with h | h
  · exact fixed_large_three_cell D (7 / 120) (113 / 1920) (by norm_num) (by norm_num)
      (by decide +kernel) (by push_cast; exact h') (by push_cast; exact h)
  rcases lt_or_ge a (19 / 320) with h' | h'
  · exact fixed_large_three_cell D (113 / 1920) (19 / 320) (by norm_num) (by norm_num)
      (by decide +kernel) (by push_cast; exact h) (by push_cast; exact h')
  rcases lt_or_ge a (29 / 480) with h | h
  · exact fixed_large_three_cell D (19 / 320) (29 / 480) (by norm_num) (by norm_num)
      (by decide +kernel) (by push_cast; exact h') (by push_cast; exact h)
  rcases lt_or_ge a (59 / 960) with h' | h'
  · exact fixed_large_three_cell D (29 / 480) (59 / 960) (by norm_num) (by norm_num)
      (by decide +kernel) (by push_cast; exact h) (by push_cast; exact h')
  exact fixed_large_three_cell D (59 / 960) (1 / 16) (by norm_num) (by norm_num)
    (by decide +kernel) (by push_cast; exact h') (by push_cast; exact hu)

end Erdos361.Reciprocal
