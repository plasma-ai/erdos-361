module

public import Erdos361.UpperBound.Outer.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform closing inequalities from band 225 onward -/

@[expose] public section

namespace Erdos361

/-- The band base is at least 74/75 of the squared cutoff on bands of index at least 225. -/
theorem sq_le_bandBase_of_225_le {k : ℕ} (hk : 225 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) :
    74 / 75 * s ^ 2 ≤ bandBase k s := by
  have hk' : (225 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hs
  have hjoin : 222 * ((k : ℝ) + 3) ^ 2 ≤ 225 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    nlinarith [sq_nonneg ((k : ℝ) - 225)]
  rcases le_total (s * (((k : ℝ) + 1) * ((k : ℝ) + 2))) ((k : ℝ) + 3) with hplateau | hramp
  · refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ hP]
    have hsq : (s * (((k : ℝ) + 1) * ((k : ℝ) + 2))) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hplateau 2
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    suffices h : 1 / ((k : ℝ) + 1) ≤ s - 74 / 75 * s ^ 2 by linarith
    rw [div_le_iff₀ (by positivity)]
    set P := ((k : ℝ) + 1) * ((k : ℝ) + 2)
    have hv : 0 ≤ s * P - ((k : ℝ) + 3) := by linarith
    have hsmall : 222 * (s * P + ((k : ℝ) + 3)) ≤ 225 * P := by nlinarith
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hsmall)]

/-- The least-element split at three twentieths of the cutoff leaves a strict margin of
at least one four-thousandth of the squared cutoff for the compression test. -/
theorem compression_margin_of_225_le {k : ℕ} (hk : 225 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) :
    (s + bandBase k s) ^ 2 - bandBase k s + s ^ 2 / 4000 ≤ (3 * s / 20) ^ 2 := by
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hs
  have hk' : (225 : ℝ) ≤ k := by exact_mod_cast hk
  have hs225 : s ≤ 1 / 225 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hB := sq_le_bandBase_of_225_le hk hs hs'
  have hB' := bandBase_le_sq (by omega) hs hs'
  have hB0 : 0 ≤ bandBase k s := (by positivity : 0 ≤ 74 / 75 * s ^ 2).trans hB
  have h1 : 2 * s * bandBase k s ≤ 2 / 225 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hB' (by positivity : (0 : ℝ) ≤ 2 * s)
    nlinarith [mul_le_mul_of_nonneg_left hs225 (sq_nonneg s)]
  have h2 : bandBase k s ^ 2 ≤ 1 / 50625 * s ^ 2 := by
    have hsq : bandBase k s ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ hB0 hB' 2
    have hs2 : s ^ 2 ≤ 1 / 50625 := by
      have := pow_le_pow_left₀ hs0 hs225 2
      linarith [show ((1 : ℝ) / 225) ^ 2 = 1 / 50625 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)]
  nlinarith [sq_nonneg s]

/-- The sharp sparse sum is strictly below the band base when the normalized least element
is at most three twentieths of the cutoff. -/
theorem sparse_closing_of_225_le {k : ℕ} (hk : 225 ≤ k) {s a : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (ha : 0 ≤ a) (hlow : 20 * a ≤ 3 * s) :
    let J : ℝ := 2 * k - 2
    let top := J * s / (1 - s)
    (1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) +
      top * a / (2 * J) + 7 * a ^ 2 / (16 * (1 - s)) < bandBase k s := by
  intro J top
  have hk' : (225 : ℝ) ≤ k := by exact_mod_cast hk
  have hks' : 1 ≤ ((k : ℝ) + 1) * s := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs225 : s ≤ 1 / 225 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hu : 0 < 1 - s := by linarith
  have hJ : 0 < J := by simp only [J]; linarith
  have htop : 448 * (1 - s) ≤ 225 * (J * s) := by
    simp only [J]
    nlinarith [mul_le_mul_of_nonneg_right hk' hs0.le]
  have hvalue : (1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) +
      top * a / (2 * J) + 7 * a ^ 2 / (16 * (1 - s)) =
      3 * s ^ 2 / (4 * (1 - s)) + 7 * (1 - s) / (12 * J ^ 2) +
        s * a / (2 * (1 - s)) + 7 * a ^ 2 / (16 * (1 - s)) := by
    simp only [top]
    field_simp
  have hfirst : 3 * s ^ 2 / (4 * (1 - s)) ≤ 225 / 224 * (3 / 4) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs225 (sq_nonneg s)]
  have hsecond : 7 * (1 - s) / (12 * J ^ 2) ≤
      225 / 224 * (7 / (12 * (448 / 225) ^ 2)) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (448 * (1 - s)) ^ 2 ≤ (225 * (J * s)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htop 2
    have hsafe : 0 ≤ (1 - s) * ((1 - s) - 224 / 225) :=
      mul_nonneg hu.le (by linarith)
    nlinarith
  have hthird : s * a / (2 * (1 - s)) ≤ 225 / 224 * (3 / 40) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs225 (sq_nonneg s),
      mul_le_mul_of_nonneg_left hlow hs0.le]
  have hfourth : 7 * a ^ 2 / (16 * (1 - s)) ≤ 225 / 224 * (63 / 6400) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hasq := pow_le_pow_left₀ (show 0 ≤ 20 * a by positivity) hlow 2
    nlinarith [mul_le_mul_of_nonneg_left hs225 (sq_nonneg s)]
  have hsum : (225 / 224 : ℝ) * (3 / 4 + 7 / (12 * (448 / 225) ^ 2) + 3 / 40 +
      63 / 6400) < 74 / 75 := by norm_num
  rw [hvalue]
  nlinarith [mul_lt_mul_of_pos_right hsum (sq_pos_of_pos hs0), sq_le_bandBase_of_225_le hk hs hs']

end Erdos361
