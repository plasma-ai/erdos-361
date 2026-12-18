module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! # The sparse-phase envelope and its right-endpoint sums -/

@[expose] public section

namespace Erdos361

/-- The bound on `J` times the density of a sparse row at scaled height `y`. It equals `1`,
`2 * y`, `2` and `3 * y / 2` on the pieces cut at `1 / 2`, `1` and `4 / 3`. -/
noncomputable def sparseEnvelope (y : ℝ) : ℝ :=
  max (max 1 (min (2 * y) 2)) (3 * y / 2)

/-- The envelope is at least one. -/
theorem one_le_sparseEnvelope (y : ℝ) : 1 ≤ sparseEnvelope y :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The envelope is continuous. -/
theorem continuous_sparseEnvelope : Continuous sparseEnvelope := by
  unfold sparseEnvelope
  fun_prop

/-- The envelope is monotone. -/
theorem sparseEnvelope_mono {t y : ℝ} (hty : t ≤ y) : sparseEnvelope t ≤ sparseEnvelope y := by
  unfold sparseEnvelope
  gcongr

/-- The envelope rises with slope at most two. -/
theorem sparseEnvelope_le_add {t y : ℝ} (hty : t ≤ y) :
    sparseEnvelope y ≤ sparseEnvelope t + 2 * (y - t) := by
  have hone := le_max_left 1 (min (2 * t) 2)
  have hmin := le_max_right 1 (min (2 * t) 2)
  have hleft := le_max_left (max 1 (min (2 * t) 2)) (3 * t / 2)
  have hright := le_max_right (max 1 (min (2 * t) 2)) (3 * t / 2)
  have hstep : min (2 * y) 2 ≤ min (2 * t) 2 + 2 * (y - t) := by
    rcases le_total (2 * t) 2 with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (2 * y) 2]
    · rw [min_eq_right h]
      linarith [min_le_right (2 * y) 2]
  unfold sparseEnvelope
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

/-- A quotient count `j` with `j - 1 ≤ r y`, divided by a relative index `r ≥ 1`, is at most
the envelope at `y`. -/
theorem div_le_sparseEnvelope {j : ℕ} {r y : ℝ} (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hjr : (j : ℝ) - 1 ≤ r * y) : (j : ℝ) / r ≤ sparseEnvelope y := by
  have hr0 : 0 < r := by linarith
  have hone := one_le_sparseEnvelope y
  have hmin : min (2 * y) 2 ≤ sparseEnvelope y := (le_max_right _ _).trans (le_max_left _ _)
  have hlin : 3 * y / 2 ≤ sparseEnvelope y := le_max_right _ _
  rw [div_le_iff₀ hr0]
  rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
  · push_cast
    nlinarith
  · push_cast at hjr ⊢
    have htwo : 2 ≤ min (2 * y) 2 * r := by
      rcases le_total (2 * y) 2 with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    nlinarith
  · have hj3' : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    nlinarith

/-- The integral of the envelope from zero to any top at least `4 / 3`. -/
theorem integral_sparseEnvelope {top : ℝ} (htop : 4 / 3 ≤ top) :
    ∫ y in (0 : ℝ)..top, sparseEnvelope y = 3 * top ^ 2 / 4 + 7 / 12 := by
  have hint (a b : ℝ) :=
    continuous_sparseEnvelope.intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) top),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (1 / 2) 1) (hint 1 top),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 1 (4 / 3)) (hint (4 / 3) top)]
  have hfirst : ∫ y in (0 : ℝ)..(1 / 2), sparseEnvelope y = ∫ _ in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hmin : min (2 * y) 2 = 2 * y := min_eq_left (by linarith [hy.2])
    have hone : max 1 (2 * y) = 1 := max_eq_left (by linarith [hy.2])
    have hlin : max 1 (3 * y / 2) = 1 := max_eq_left (by linarith [hy.2])
    simp only [sparseEnvelope, hmin, hone, hlin]
  have hsecond : ∫ y in (1 / 2 : ℝ)..1, sparseEnvelope y = ∫ y in (1 / 2 : ℝ)..1, 2 * y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hmin : min (2 * y) 2 = 2 * y := min_eq_left (by linarith [hy.2])
    have hone : max 1 (2 * y) = 2 * y := max_eq_right (by linarith [hy.1])
    have hlin : max (2 * y) (3 * y / 2) = 2 * y := max_eq_left (by linarith [hy.1])
    simp only [sparseEnvelope, hmin, hone, hlin]
  have hthird : ∫ y in (1 : ℝ)..(4 / 3), sparseEnvelope y = ∫ _ in (1 : ℝ)..(4 / 3), (2 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hmin : min (2 * y) 2 = 2 := min_eq_right (by linarith [hy.1])
    have hone : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
    have hlin : max 2 (3 * y / 2) = 2 := max_eq_left (by linarith [hy.2])
    simp only [sparseEnvelope, hmin, hone, hlin]
  have hlast : ∫ y in (4 / 3 : ℝ)..top, sparseEnvelope y = ∫ y in (4 / 3 : ℝ)..top, 3 / 2 * y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le htop] at hy
    have hmin : min (2 * y) 2 = 2 := min_eq_right (by linarith [hy.1])
    have hone : max (1 : ℝ) 2 = 2 := max_eq_right (by norm_num)
    have hlin : max 2 (3 * y / 2) = 3 * y / 2 := max_eq_right (by linarith [hy.1])
    simp only [sparseEnvelope, hmin, hone, hlin]
    ring
  rw [hfirst, hsecond, hthird, hlast, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- One right-endpoint rectangle of width `w` exceeds the integral by at most `w ^ 2`, since the
envelope has slope at most two. -/
theorem mul_sparseEnvelope_le (y w : ℝ) (hw : 0 ≤ w) :
    w * sparseEnvelope y ≤ (∫ t in (y - w)..y, sparseEnvelope t) + w ^ 2 := by
  have hline : Continuous fun t : ℝ => sparseEnvelope y - 2 * (y - t) := by fun_prop
  have hle : ∫ t in (y - w)..y, (sparseEnvelope y - 2 * (y - t)) ≤
      ∫ t in (y - w)..y, sparseEnvelope t := by
    refine intervalIntegral.integral_mono_on (by linarith) (hline.intervalIntegrable _ _)
      (continuous_sparseEnvelope.intervalIntegrable _ _) fun t ht => ?_
    linarith [sparseEnvelope_le_add ht.2]
  have hvalue : ∫ t in (y - w)..y, (sparseEnvelope y - 2 * (y - t)) =
      w * sparseEnvelope y - w ^ 2 := by
    have hsplit : (fun t : ℝ => sparseEnvelope y - 2 * (y - t)) =
        fun t => (sparseEnvelope y - 2 * y) + 2 * t := by
      funext t
      ring
    have hconst : IntervalIntegrable (fun _ : ℝ => sparseEnvelope y - 2 * y)
        MeasureTheory.volume (y - w) y := intervalIntegrable_const
    have hid : IntervalIntegrable (fun t : ℝ => 2 * t) MeasureTheory.volume (y - w) y :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add hconst hid, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  linarith

/-- Right-endpoint sums at the heights `y - i * w` for `i < M`. -/
theorem sum_sparseEnvelope_le (y w : ℝ) (hw : 0 ≤ w) (M : ℕ) :
    ∑ i ∈ Finset.range M, w * sparseEnvelope (y - i * w) ≤
      (∫ t in (y - M * w)..y, sparseEnvelope t) + M * w ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep := mul_sparseEnvelope_le (y - M * w) w hw
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_sparseEnvelope.intervalIntegrable (μ := MeasureTheory.volume)
        (y - (M + 1 : ℕ) * w) (y - M * w))
      (continuous_sparseEnvelope.intervalIntegrable (μ := MeasureTheory.volume) (y - M * w) y)
    rw [show y - M * w - w = y - (M + 1 : ℕ) * w by push_cast; ring] at hstep
    rw [Finset.sum_range_succ]
    push_cast at hsplit hstep ⊢
    linarith

/-- The right-endpoint sums stay below the integral from zero to any larger top, plus the
rectangle errors. -/
theorem sum_sparseEnvelope_le_integral {y w top : ℝ} (hw : 0 ≤ w) {M : ℕ} (hM : M * w ≤ y)
    (hy : y ≤ top) :
    ∑ i ∈ Finset.range M, w * sparseEnvelope (y - i * w) ≤
      (∫ t in (0 : ℝ)..top, sparseEnvelope t) + M * w ^ 2 := by
  have hmono : ∫ t in (y - M * w)..y, sparseEnvelope t ≤ ∫ t in (0 : ℝ)..top, sparseEnvelope t :=
    intervalIntegral.integral_mono_interval (by linarith)
      (sub_le_self y (mul_nonneg (Nat.cast_nonneg M) hw)) hy
      (MeasureTheory.ae_of_all _ fun t => (zero_le_one.trans (one_le_sparseEnvelope t)))
      (continuous_sparseEnvelope.intervalIntegrable _ _)
  linarith [sum_sparseEnvelope_le y w hw M]

end Erdos361
