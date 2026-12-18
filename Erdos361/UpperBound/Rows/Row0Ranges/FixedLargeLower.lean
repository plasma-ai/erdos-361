module

public import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorWords
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorG38
import Erdos361.UpperBound.Rows.Row25.HighDonorRows
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Four-window cells at the fixed cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Row0Ranges

open Certificates.Row25High

private def fourCell (l u : ℚ) : Cell :=
  ⟨7 / 30, 7 / 30, l * (30 / 7), u * (30 / 7), 4, .empty⟩

private def fourTrim (l : ℚ) (i h : ℕ) : ℚ :=
  max 0 (7 / 30 - i * l - (1 + l) / h)

private def fourChecks (l u B₁ B₂ : ℚ) (h : ℕ) : Prop :=
  pureOK (fourCell l u) 1 6 (fourTrim l 1 6) B₁ = true ∧
  pureOK (fourCell l u) 2 h (fourTrim l 2 h) B₂ = true ∧
  donorOK (fourCell l u) 3 (1 / 30 - 26 * u / 51) = true ∧
  u / 3 + B₁ / 3 + B₂ + (7 / 30 - 4 * l) / 5 ≤ 1 / 30 ∧
  67 * u / 256 + B₁ + 3 * B₂ / 4 + (7 / 30 - 4 * l) / 7 ≤ 1 / 30

private instance (l u B₁ B₂ : ℚ) (h : ℕ) : Decidable (fourChecks l u B₁ B₂ h) := by
  unfold fourChecks
  infer_instance

/-- At most four donor parameters pay for all three mixed words. Parameters five
and six pay for the three-top two-middle word. Every other donor pays by packing. -/
private theorem four_cell_scaled (l u B₁ B₂ : ℚ) (h : ℕ) (hlo : 1 / 18 < l) (hhi : u ≤ 7 / 120)
    (hc : fourChecks l u B₁ B₂ h) : Range l u := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hl hu hex
  have hl' := (Rat.cast_lt (K := ℝ)).mpr hlo
  have hu' := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hl' hu'
  have hdiv := hS.mono fun _ hn => hn.1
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
  have hmix := g38_strict_mixed hP hdiv hex (by linarith) (by linarith)
    (t := 7 / 30 - 2 * a) (by linarith) (by linarith) (by linarith)
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      windowMass P a (7 / 30 - 2 * a) + P (7 / 30 - 3 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring,
      show 7 / 30 - 2 * a - a = 7 / 30 - 3 * a by ring]
    ring
  have hhard (hp : 7 * P (7 / 30 - 3 * a) ≤ 7 / 30 - 4 * a) : False := by
    linarith only [hsum, hmix, hm₁, hm₂, hp, h₇, hu, hl, hex]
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
      h₅, hsum, hex, hl, hu]
  · have hm := exterior_donor_word hP hdiv ha D (by linarith) hp hdD
      (v := 7 / 30 - a) (u := 7 / 30 - 2 * a) (b := 2) (c := 1) (h := 1) (j := 7)
      (by norm_num; linarith) (by norm_num; linarith) (by decide)
      (by norm_num; linarith) (by omega)
    have hm' := exterior_donor_word hP hdiv ha D (by linarith) hp hdD
      (v := 7 / 30 - a) (u := 7 / 30 - 2 * a) (b := 2) (c := 1) (h := 3) (j := 4)
      (by norm_num; linarith) (by norm_num; linarith) (by decide)
      (by norm_num; linarith) (by omega)
    norm_num at hm hm'
    linarith only [htop, hm, hm', hp₃, hu, hsum, hex]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The three four-window FixedLarge intervals and their adjacent G38 cell. -/
theorem fixedLarge_four_windows_scaled : Range (7 / 125) (7 / 120) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (14091 / 250000) with h | h
  · refine ⟨_, _, hlo, h, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      four_cell_scaled (7 / 125) (14091 / 250000) (231 / 20000) (749 / 100000) 8
        (by norm_num) (by norm_num) (by decide +kernel)
  rcases le_or_gt a (57 / 1000) with h' | h'
  · refine ⟨_, _, h.le, h', ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      four_cell_scaled (14091 / 250000) (57 / 1000) (227219 / 20250000) (969 / 128000) 8
        (by norm_num) (by norm_num) (by decide +kernel)
  rcases le_or_gt a (11 / 190) with h | h
  · refine ⟨_, _, h'.le, h, ?_⟩
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      four_cell_scaled (57 / 1000) (11 / 190) (8161 / 769500) (187 / 24320) 8
        (by norm_num) (by norm_num) (by decide +kernel)
  refine ⟨_, _, h.le, hhi, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    four_cell_scaled (11 / 190) (7 / 120) (17 / 1620) (7 / 960) 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Erdos361.Row0Ranges
