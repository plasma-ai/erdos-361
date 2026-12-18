module

public import Erdos361.UpperBound.Rows.Row20.Basic
import all Erdos361.UpperBound.Anchors.A15.HighThirdRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict fixed-order bounds in the third interval of minimum scales

The two endpoint scores leave only rank two at orders 8, 9, 11 and 13.
For orders at least 25 the continuous bound on the support density suffices.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row20 A15

private theorem third_large_rank_lt {a j e v y m : ℝ} (he : 25 ≤ e)
    (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5)
    (hv : v ≤ a / 4) (hg : v + y ≤ a / 2) (hr : (2 * j - 1) * a ≤ y * e)
    (hm : m ≤ a / 2 + v + (anchor - 4 * a) * j / e) : m < benchmark := by
  have he₀ : 0 < e := by linarith only [he]
  let r := j / e
  have hmul : (2 * j - 1) * a / e ≤ y := (div_le_iff₀ he₀).mpr hr
  have hdiv : (2 * j - 1) * a / e = 2 * a * r - a / e := by dsimp [r]; ring
  rw [hdiv] at hmul
  have hm' : m ≤ a / 2 + v + (anchor - 4 * a) * r := by simpa only [mul_div_assoc, r] using hm
  have hc : 0 ≤ anchor - 4 * a := by norm_num [anchor] at har ⊢; linarith only [har]
  have hc₂ : anchor - 4 * a ≤ 2 * a := by norm_num [anchor] at hal ⊢; linarith only [hal]
  have hbd : m ≤ anchor / 8 + a / 4 + (anchor - 4 * a) * (1 / (2 * e)) := by
    by_cases h : r ≤ 1 / 8 + 1 / (2 * e)
    · nlinarith only [hm', hv, mul_le_mul_of_nonneg_left h hc]
    · have hnon := sub_nonneg.mpr (le_of_not_ge h)
      have hprod := mul_nonneg (sub_nonneg.mpr hc₂) hnon
      have heq : a * (1 / (2 * e)) = a / e / 2 := by field_simp
      nlinarith only [hm', hg, hmul, hprod, heq]
  have hfrac : 1 / (2 * e) ≤ (1 / 50 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * e)).mpr
    linarith only [he]
  norm_num [anchor, benchmark] at har hbd ⊢
  have hprod := mul_le_mul_of_nonneg_left hfrac hc
  norm_num [anchor] at hprod
  linarith only [hbd, hprod, har]

private theorem third_rank_corners :
    ∀ e j : Fin 25, ¬ e.val ∣ 420 → j.val ≤ e.val →
      ¬ ((e.val = 8 ∨ e.val = 9 ∨ e.val = 11 ∨ e.val = 13) ∧ j.val = 2) →
      score e.val j.val (1223 / 23100) < 3 / 56 ∧ score e.val j.val (921 / 15400) < 3 / 56 := by
  decide +kernel

/-- Strictness of the rank and site bounds outside the four exceptional pairs. -/
theorem two_band_mid_third_rank {e j : ℕ} (he₀ : 0 < e) (heD : ¬ e ∣ 420) (hj : j ≤ e)
    (hex : ¬ ((e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13) ∧ j = 2))
    {a v y m : ℝ} (hal : 1223 / 23100 ≤ a) (har : a ≤ anchor / 5)
    (hv : v ≤ a / 4) (hg : v + y ≤ a / 2) (hr : (2 * (j : ℝ) - 1) * a ≤ y * e)
    (hm : m ≤ a / 2 + v + (anchor - 4 * a) * j / e) : m < benchmark := by
  rcases le_or_gt 25 e with he | he
  · exact third_large_rank_lt (by exact_mod_cast he) hal har hv hg hr hm
  obtain ⟨hleft, hright⟩ := third_rank_corners ⟨e, he⟩ ⟨j, hj.trans_lt he⟩ heD hj hex
  norm_num [anchor] at har hm
  unfold benchmark
  have he' : (0 : ℝ) < e := by exact_mod_cast he₀
  have ha : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1223 / 23100).trans hal
  have hyv := (div_le_iff₀ he').mpr hr
  let r : ℝ := min (1 / 4) (1 / 2 - (2 * (j : ℝ) - 1) / e)
  have hv' : v ≤ a * r := by
    dsimp only [r]
    rw [mul_min_of_nonneg _ _ ha]
    apply le_min
    · linarith only [hv]
    · have heq : (2 * (j : ℝ) - 1) * a / e = a * ((2 * (j : ℝ) - 1) / e) := by ring
      nlinarith only [hg, hyv, heq]
  let slope : ℝ := 1 / 2 + r - 4 * (j : ℝ) / e
  let y₀ : ℝ := (921 / 3080) * (j : ℝ) / e
  have hm' : m ≤ y₀ + a * slope := by
    have heq : a / 2 + a * r + (921 / 3080 - 4 * a) * j / e = y₀ + a * slope := by
      dsimp [y₀, slope]; ring
    linarith only [hm, hv', heq]
  have hreal (z : ℚ) (hz : score e j z < 3 / 56) : y₀ + (z : ℝ) * slope < 3 / 56 := by
    have hz' : ((score e j z : ℚ) : ℝ) < (((3 / 56 : ℚ)) : ℝ) := by exact_mod_cast hz
    norm_num [score, rate, Rat.cast_min] at hz'
    have heq : y₀ + (z : ℝ) * slope = (z : ℝ) / 2 + (z : ℝ) * r +
        (921 / 3080 - 4 * (z : ℝ)) * j / e := by dsimp [y₀, slope]; ring
    rw [heq]
    simpa only [r] using hz'
  by_cases hslope : 0 ≤ slope
  · have h := hreal (921 / 15400) hright
    norm_num at h
    linarith only [h, hm', mul_le_mul_of_nonneg_right har hslope]
  · have h := hreal (1223 / 23100) hleft
    norm_num at h
    linarith only [h, hm', mul_le_mul_of_nonpos_right hal (le_of_not_ge hslope)]

end Erdos361.Reciprocal
