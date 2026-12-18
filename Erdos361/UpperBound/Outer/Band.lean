module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The base of a reciprocal band and the closing sparse-phase inequality -/

@[expose] public section

namespace Erdos361

/-- The base of the reciprocal band of index `k`: the larger of the seed scores
`1 / ((k + 1) (k + 2))` of index `k + 1` and `s - 1 / (k + 1)` of index `k`. -/
noncomputable def bandBase (k : ℕ) (s : ℝ) : ℝ :=
  max (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) (s - 1 / ((k : ℝ) + 1))

/-- The base is at most the square of the cutoff on its band. -/
theorem bandBase_le_sq {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 1 / ((k : ℝ) + 1) ≤ s)
    (hs' : s ≤ 1 / k) : bandBase k s ≤ s ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hks' : 1 ≤ ((k : ℝ) + 1) * s := by
    have h := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ k + 1 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hs
  apply max_le
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have h : s - s ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hks) (sub_nonneg.mpr hk')]
    linarith

/-- On every band of index at least `550` the base exceeds `547 / 550` of the squared cutoff. -/
theorem sq_le_bandBase {k : ℕ} (hk : 550 ≤ k) {s : ℝ} (hs : 1 / ((k : ℝ) + 1) ≤ s)
    (hs' : s ≤ 1 / k) : 547 / 550 * s ^ 2 ≤ bandBase k s := by
  have hk' : (550 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hs
  -- The join `s₀ = (k + 3) / ((k + 1) (k + 2))` satisfies the inequality with the plateau value.
  have hjoin : 547 * ((k : ℝ) + 3) ^ 2 ≤ 550 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by nlinarith
  rcases le_total (s * (((k : ℝ) + 1) * ((k : ℝ) + 2))) ((k : ℝ) + 3) with hplateau | hramp
  · refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ hP]
    have hsq : (s * (((k : ℝ) + 1) * ((k : ℝ) + 2))) ^ 2 ≤ ((k : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hplateau 2
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    suffices h : 1 / ((k : ℝ) + 1) ≤ s - 547 / 550 * s ^ 2 by linarith
    rw [div_le_iff₀ (by positivity)]
    -- Write `s = s₀ + v` with `v ≥ 0`; the plateau value covers `s₀` and the slope covers `v`.
    set P := ((k : ℝ) + 1) * ((k : ℝ) + 2)
    have hv : 0 ≤ s * P - ((k : ℝ) + 3) := by linarith
    have hsmall : 547 * (s * P + ((k : ℝ) + 3)) ≤ 550 * P := by nlinarith
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hsmall)]

/-- The cutoff is at most `k + 3` times the base. -/
theorem le_mul_bandBase (k : ℕ) (s : ℝ) : s ≤ ((k : ℝ) + 3) * bandBase k s := by
  have hB1 : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ bandBase k s := le_max_left _ _
  have hB2 : s - 1 / ((k : ℝ) + 1) ≤ bandBase k s := le_max_right _ _
  have hident : ((k : ℝ) + 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 / ((k : ℝ) + 1) := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hB1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
  linarith

/-- For every positive integer `e`, `s - 1 / (k + e)` is at most `e` times the base. -/
theorem sub_le_mul_bandBase (k : ℕ) {e : ℕ} (he : 1 ≤ e) (s : ℝ) :
    s - 1 / ((k : ℝ) + e) ≤ e * bandBase k s := by
  have hB1 : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ bandBase k s := le_max_left _ _
  have hB2 : s - 1 / ((k : ℝ) + 1) ≤ bandBase k s := le_max_right _ _
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  -- `(e - 1)(e - 2) ≥ 0` for every positive integer `e`.
  have hquad : (0 : ℝ) ≤ ((e : ℝ) - 1) * ((e : ℝ) - 2) := by
    rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | h2
    · simp
    · have : (2 : ℝ) ≤ e := by exact_mod_cast h2
      nlinarith
  have hgap : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + e) ≤
      ((e : ℝ) - 1) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hquad (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  have hmul := mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ (e : ℝ) - 1)
  linarith

/-- On every band of index at least `550`, `(s + B)² - B ≤ 2751 s² / 302500`. -/
theorem sq_add_bandBase_sub_le {k : ℕ} (hk : 550 ≤ k) {s : ℝ} (hs : 1 / ((k : ℝ) + 1) ≤ s)
    (hs' : s ≤ 1 / k) : (s + bandBase k s) ^ 2 - bandBase k s ≤ 2751 / 302500 * s ^ 2 := by
  have hk' : (550 : ℝ) ≤ k := by exact_mod_cast hk
  have hB := sq_le_bandBase hk hs hs'
  have hB' := bandBase_le_sq (by omega) hs hs'
  have hs0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hs
  have hs550 : s ≤ 1 / 550 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hB0 : 0 ≤ bandBase k s := le_trans (by positivity) hB
  have h1 : 2 * s * bandBase k s ≤ 2 / 550 * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hB' (by positivity : (0 : ℝ) ≤ 2 * s)
    nlinarith [mul_le_mul_of_nonneg_left hs550 (sq_nonneg s)]
  have h2 : bandBase k s ^ 2 ≤ 1 / 550 ^ 2 * s ^ 2 := by
    have hsq : bandBase k s ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ hB0 hB' 2
    have hs2 : s ^ 2 ≤ 1 / 550 ^ 2 := by
      have := pow_le_pow_left₀ hs0 hs550 2
      linarith [show ((1 : ℝ) / 550) ^ 2 = 1 / 550 ^ 2 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)]
  nlinarith

/-- The closing inequality of the sparse phase. With `J = 2k - 2`, `λ = J s / (1 - s)` and a
least element below `96 / 1000` of the cutoff, the integral bound plus the rectangle error is
strictly below the base. -/
theorem sparse_closing {k : ℕ} (hk : 550 ≤ k) {s a : ℝ} (hs : 1 / ((k : ℝ) + 1) ≤ s)
    (hs' : s ≤ 1 / k) (ha : 0 ≤ a) (hlow : 1000 * a < 96 * s) :
    let J : ℝ := 2 * k - 2
    let top := J * s / (1 - s)
    (1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) + top * a / J < bandBase k s := by
  intro J top
  have hk' : (550 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hks' : 1 ≤ ((k : ℝ) + 1) * s := by
    have h := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ k + 1 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 < s := by nlinarith
  have hs1 : 550 * s ≤ 1 := by nlinarith
  have hu : 0 < 1 - s := by linarith
  have hJ : 0 < J := by simp only [J]; linarith
  -- The scaled top `λ` is at least `2 - 2 / 550`.
  have htop : 1098 * (1 - s) ≤ 550 * (J * s) := by simp only [J]; nlinarith
  have hvalue : (1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12) + top * a / J =
      3 * s ^ 2 / (4 * (1 - s)) + 7 * (1 - s) / (12 * J ^ 2) + s * a / (1 - s) := by
    simp only [top]
    field_simp
  have hfirst : 3 * s ^ 2 / (4 * (1 - s)) ≤ 550 / 549 * (3 / 4) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  have hsecond : 7 * (1 - s) / (12 * J ^ 2) ≤
      550 / 549 * (7 / (12 * (1098 / 550) ^ 2)) * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : (1098 * (1 - s)) ^ 2 ≤ (550 * (J * s)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htop 2
    nlinarith
  have hthird : s * a / (1 - s) < 550 / 549 * (96 / 1000) * s ^ 2 := by
    rw [div_lt_iff₀ hu]
    nlinarith
  have hbase := sq_le_bandBase hk hs hs'
  rw [hvalue]
  nlinarith

end Erdos361
