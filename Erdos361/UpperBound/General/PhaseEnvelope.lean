module

public import Erdos361.UpperBound.General.PhaseIntegral
public import Erdos361.UpperBound.General.PhaseRounding
import Erdos361.UpperBound.General.PhaseRoundingMoment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating pair rows and bounding the terminal correction -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace Erdos361

/-- **Integral comparison.** Right rectangles of width `1/e` under an antitone function give the
discrete lower bound on its integral. -/
theorem rankRightRectangles_le_integral {f : ℝ → ℝ} (hf : Antitone f) {e : ℝ} (he : 0 < e)
    (m : ℕ) : (∑ j ∈ Finset.range m, f (((j : ℝ) + 1) / e) / e) ≤ ∫ z in 0..(m / e), f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hends : (m : ℝ) / e ≤ ((m : ℝ) + 1) / e :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
    have hwidth : ((m : ℝ) + 1) / e - (m : ℝ) / e = 1 / e := by rw [← sub_div, add_sub_cancel_left]
    have hterm : f (((m : ℝ) + 1) / e) / e ≤ ∫ z in (m / e)..(((m : ℝ) + 1) / e), f z := by
      calc
        _ = ∫ _ in (m / e)..(((m : ℝ) + 1) / e), f (((m : ℝ) + 1) / e) := by
          rw [intervalIntegral.integral_const, hwidth, smul_eq_mul, one_div_mul_eq_div]
        _ ≤ _ := intervalIntegral.integral_mono_on hends intervalIntegrable_const hf.intervalIntegrable
          (fun _ hz => hf hz.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable]
    exact add_le_add ih hterm

/-- **Integration.** The late part of the integral is paired about the midpoint `1/4` with
reflection `u ↦ 1/2 - u`. -/
theorem integral_le_of_terminalPairRows {f χ : ℝ → ℝ} {s : ℝ} (hf : Monotone f)
    (hs₀ : 1 / 4 ≤ s)
    (hχ : IntervalIntegrable χ volume (1 / 2 - s) (1 / 4))
    (hpair : ∀ u ∈ Icc (1 / 2 - s) (1 / 4), f u + f (1 / 2 - u) ≤ χ u) :
    (∫ z in 0..s, f z) ≤ (∫ z in 0..(1 / 2 - s), f z) + ∫ z in (1 / 2 - s)..(1 / 4), χ z := by
  let A := 1 / 2 - s
  have hA : A ≤ 1 / 4 := by dsimp [A]; linarith
  have hreflect : Antitone (fun z : ℝ => f (1 / 2 - z)) :=
    fun _ _ h => hf (sub_le_sub_left h _)
  have hreflectEq : (∫ z in A..(1 / 4), f (1 / 2 - z)) = ∫ z in (1 / 4)..s, f z := by
    rw [intervalIntegral.integral_comp_sub_left, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
      show (1 / 2 : ℝ) - A = s by dsimp [A]; ring]
  have hlater := intervalIntegral.integral_mono_on hA
    (hf.intervalIntegrable.add hreflect.intervalIntegrable) hχ hpair
  rw [intervalIntegral.integral_add hf.intervalIntegrable hreflect.intervalIntegrable, hreflectEq] at hlater
  change (∫ z in 0..s, f z) ≤ (∫ z in 0..A, f z) + ∫ z in A..(1 / 4), χ z
  calc
    (∫ z in 0..s, f z) = (∫ z in 0..A, f z) +
        ((∫ z in A..(1 / 4), f z) + ∫ z in (1 / 4)..s, f z) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable,
        intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable]
    _ ≤ _ := add_le_add le_rfl hlater

/-- **Profile bound.** An eventual complementary pair cap bounds the late integral. The initial
integral costs the corresponding prefix density and the terminal rounding costs at most three
eighths of the least scale. -/
theorem profile_le_of_terminalPairRows {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {χ : ℝ → ℝ} (hP : StandingProfile l S P a)
    (hs₀ : 1 / 4 ≤ s) (hs₁ : s ≤ 1 / 2)
    (hx : ∀ᶠ n in l, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n)
    (hχ : IntervalIntegrable χ volume (1 / 2 - s) (1 / 4))
    (hpair : ∀ᶠ n in l, ∀ u ∈ Icc (1 / 2 - s) (1 / 4),
      phaseDensity (S n) n (leastPositive (S n)) u +
        phaseDensity (S n) n (leastPositive (S n)) (1 / 2 - u) ≤ χ u) :
    P s ≤ P (1 / 2 - s) + (∫ z in (1 / 2 - s)..(1 / 4), χ z) + 3 * a / 8 := by
  let A := 1 / 2 - s
  let J := ∫ z in A..(1 / 4), χ z
  let x (n : ℕ) := leastPositive (S n)
  have hA : 0 ≤ A := sub_nonneg.mpr hs₁
  have hs : 0 ≤ s := by linarith
  have herr := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hscale := (tendsto_const_nhds (x := (3 : ℝ))).mul hP.scale |>.div_const 8
  have hlim : Tendsto (fun n : ℕ => prefixDensity (S n) n A + 1 / n + J + 3 * ((x n : ℝ) / n) / 8)
      l (𝓝 (P A + J + 3 * a / 8)) := by
    simpa only [add_zero] using (((hP.tendsto A).add herr).add tendsto_const_nhds).add hscale
  apply le_of_tendsto_of_tendsto (hP.tendsto s) hlim
  filter_upwards [hx, hpair, hP.omits, hP.le_atTop (eventually_gt_atTop 0)] with n hxn hpairn hn hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hcount : 2 * ⌊s * n⌋₊ ≤ n := by
    have hfloor := Nat.floor_le (mul_nonneg hs hn'.le)
    have hmul := mul_le_mul_of_nonneg_right hs₁ hn'.le
    exact_mod_cast (show 2 * (⌊s * n⌋₊ : ℝ) ≤ n by linarith)
  have hbudget : 2 * ⌊s * n⌋₊ + 1 ≤ n + x n := by dsimp [x]; omega
  have hround := phaseDensity_finite_rounding hn₀ hxn.2 hxn.1 hs hn hbudget
  have hupper := hround.2.1.trans hround.2.2
  have hlate := integral_le_of_terminalPairRows (phaseDensity_monotone (S n) n (x n)) hs₀ hχ hpairn
  have hearly := phaseDensity_integral_le hn₀ hxn.2 hxn.1 hA
  have hcost : 3 * ((x n : ℝ) / n) / 8 = 3 * (x n : ℝ) / (8 * n) := by
    field_simp
  rw [hcost]
  dsimp only [A, J, x] at *
  linarith only [hupper, hlate, hearly]

/-- **Clamping.** Increasing the bound on the early integral can only increase the combined
integral and rounding estimate, as long as both densities are admissible. -/
theorem earlyIntegral_add_phaseRounding_mono {a A θ I J : ℝ} (ha : 0 ≤ a) (hA : 2 * a ≤ A)
    (hspan : a < A) (hI : 0 ≤ I) (hIJ : I ≤ J) (hJ : J ≤ (A - a) / 2)
    (hθ : θ ∈ Icc 0 1) :
    I + a * phaseRounding (1 / 2 - I / (A - a)) θ ≤
      J + a * phaseRounding (1 / 2 - J / (A - a)) θ := by
  have hden := sub_pos.mpr hspan
  have hqJ : 0 ≤ 1 / 2 - J / (A - a) := sub_nonneg.mpr
    ((div_le_iff₀ hden).mpr (by linarith))
  have hqJI : 1 / 2 - J / (A - a) ≤ 1 / 2 - I / (A - a) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hIJ hden.le) _
  have hqI : 1 / 2 - I / (A - a) ≤ 1 / 2 := sub_le_self _ (div_nonneg hI hden.le)
  have hcompare := (phaseRounding_sub_bounds hqJ hqJI hqI hθ).2
  have hdiff : (1 / 2 - I / (A - a)) - (1 / 2 - J / (A - a)) = (J - I) / (A - a) := by
    rw [sub_div]
    ring
  rw [hdiff] at hcompare
  have hbound : a * ((J - I) / (A - a)) ≤ J - I := by
    calc
      _ = (a / (A - a)) * (J - I) := by field_simp
      _ ≤ 1 * (J - I) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hden).mpr (by linarith)) (sub_nonneg.mpr hIJ)
      _ = _ := one_mul _
  linarith only [(mul_le_mul_of_nonneg_left hcompare ha).trans hbound]

end Erdos361
