module

public import Erdos361.UpperBound.Shared.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Integrals of projected prefixes

Integrating the exact last-window count gives a lower bound on the prefix density. The count
includes the zero residue before the first period. -/

@[expose] public section

open MeasureTheory Set

namespace Erdos361

/-- The projected prefix count divided by its period, as a function of the cutoff. -/
noncomputable def phaseDensity (S : AddSubmonoid ℕ) (n x : ℕ) (z : ℝ) : ℝ :=
  (rowResidues S x ⌊z * n⌋₊).card / (x : ℝ)

/-- Projected prefixes increase with the cutoff. -/
theorem phaseDensity_monotone (S : AddSubmonoid ℕ) (n x : ℕ) :
    Monotone (phaseDensity S n x) := by
  intro z w hzw
  unfold phaseDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
  exact_mod_cast Finset.card_le_card (rowResidues_mono S x
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hzw (Nat.cast_nonneg n))))

/-- At a nonnegative cutoff, the projected density counts a last window and the
zero residue if the cutoff lies below the period. -/
theorem phaseDensity_eq_window {S : AddSubmonoid ℕ} {n x : ℕ} {z : ℝ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) (hz : 0 ≤ z) :
    phaseDensity S n x z =
      (prefixDensity S n z - prefixDensity S n (z - (x : ℝ) / n)) / ((x : ℝ) / n) +
        (if z < (x : ℝ) / n then 1 else 0) / (x : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx₀
  have hshift : (z - (x : ℝ) / n) * n = z * n - x := by
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
  have hsmall : ⌊z * n⌋₊ < x ↔ z < (x : ℝ) / n :=
    (Nat.floor_lt (mul_nonneg hz hn'.le)).trans (lt_div_iff₀ hn').symm
  have hcount := Shared.card_rowResidues_add (T := ⌊z * n⌋₊) hx hx₀
  have hcount' : ((rowResidues S x ⌊z * n⌋₊).card : ℝ) =
      (semigroupPrefixCard S ⌊z * n⌋₊ : ℝ) - semigroupPrefixCard S (⌊z * n⌋₊ - x) +
        (if z < (x : ℝ) / n then 1 else 0) := by
    by_cases h : z < (x : ℝ) / n
    · rw [ite_eq_left (hsmall.mpr h)] at hcount
      have hreal : ((rowResidues S x ⌊z * n⌋₊).card : ℝ) +
          semigroupPrefixCard S (⌊z * n⌋₊ - x) = semigroupPrefixCard S ⌊z * n⌋₊ + 1 := by
        exact_mod_cast hcount
      rw [ite_eq_left h]
      linarith
    · rw [ite_eq_right (hsmall.not.mpr h)] at hcount
      have hreal : ((rowResidues S x ⌊z * n⌋₊).card : ℝ) +
          semigroupPrefixCard S (⌊z * n⌋₊ - x) = semigroupPrefixCard S ⌊z * n⌋₊ + 0 := by
        exact_mod_cast hcount
      rw [ite_eq_right h]
      linarith
  simp only [phaseDensity, prefixDensity, hshift, Nat.floor_sub_natCast, hcount']
  field_simp [hn'.ne', hx'.ne']

/-- The zero residue contributes up to the first period. -/
private theorem integral_phaseStep {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (∫ z in 0..t, if z < a then (1 : ℝ) else 0) = min t a := by
  have hu : min t a ∈ Icc 0 t := ⟨le_min ht ha, min_le_left _ _⟩
  calc
    _ = ∫ z in 0..t, (Iic (min t a)).indicator (fun _ => (1 : ℝ)) z := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne a] with z hz hzt
      have hzt' : z ∈ Ioc 0 t := by simpa only [uIoc_of_le ht] using hzt
      have heq : z < a ↔ z ≤ min t a :=
        ⟨fun h => le_min hzt'.2 h.le, fun h => lt_of_le_of_ne ((le_min_iff.mp h).2) hz⟩
      simp [Set.indicator, heq]
    _ = ∫ _ in 0..(min t a), (1 : ℝ) := intervalIntegral.integral_indicator hu
    _ = min t a := by simp [intervalIntegral.integral_const]

/-- The integrated projected density is the average prefix density over the last
period, with the integral of the initial zero-residue correction. -/
theorem phaseDensity_integral_eq {S : AddSubmonoid ℕ} {n x : ℕ} {t : ℝ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) (ht : 0 ≤ t) :
    let a := (x : ℝ) / n
    (∫ z in 0..t, phaseDensity S n x z) =
      (∫ z in (t - a)..t, prefixDensity S n z) / a + min t a / (x : ℝ) := by
  intro a
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg n)
  have hF : Monotone (prefixDensity S n) := fun _ _ h => Shared.prefixDensity_mono S n h
  have hFshift : Monotone (fun z : ℝ => prefixDensity S n (z - a)) :=
    fun _ _ h => hF (sub_le_sub_right h a)
  let step (z : ℝ) : ℝ := if z < a then 1 else 0
  have hstep : Antitone step := by
    intro z w hzw
    by_cases hw : w < a
    · simp [step, hw, hzw.trans_lt hw]
    · simp only [step, ite_eq_right hw]
      split_ifs <;> norm_num
  have hZ : (∫ z in (-a)..0, prefixDensity S n z) = 0 := by
    calc
      _ = ∫ _ in (-a)..0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le (neg_nonpos.mpr ha)] at hz
        exact Shared.prefixDensity_of_nonpos S n hz.2
      _ = 0 := intervalIntegral.integral_zero
  have hdiff : (∫ z in 0..t, prefixDensity S n z - prefixDensity S n (z - a)) =
      ∫ z in (t - a)..t, prefixDensity S n z := by
    rw [intervalIntegral.integral_sub hF.intervalIntegrable hFshift.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right, zero_sub]
    have hshift : (∫ z in (-a)..(t - a), prefixDensity S n z) =
        ∫ z in 0..(t - a), prefixDensity S n z := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := 0) hF.intervalIntegrable hF.intervalIntegrable, hZ, zero_add]
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := t - a) (c := t) hF.intervalIntegrable hF.intervalIntegrable,
      add_sub_cancel_left]
  have hiF : IntervalIntegrable
      (fun z : ℝ => (prefixDensity S n z - prefixDensity S n (z - a)) / a) volume 0 t := by
    have hiDiff : IntervalIntegrable
        (fun z : ℝ => prefixDensity S n z - prefixDensity S n (z - a)) volume 0 t :=
      hF.intervalIntegrable.sub hFshift.intervalIntegrable
    simpa only [div_eq_mul_inv, Pi.smul_def, smul_eq_mul, mul_comm] using hiDiff.smul a⁻¹
  have hiStep : IntervalIntegrable (fun z : ℝ => step z / (x : ℝ)) volume 0 t := by
    simpa only [div_eq_mul_inv, Pi.smul_def, smul_eq_mul, mul_comm] using
      (hstep.intervalIntegrable (a := 0) (b := t)).smul ((x : ℝ)⁻¹)
  calc
    _ = ∫ z in 0..t, (prefixDensity S n z - prefixDensity S n (z - a)) / a + step z / (x : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le ht] at hz
      exact phaseDensity_eq_window hn hx hx₀ hz.1
    _ = _ := by
      rw [intervalIntegral.integral_add hiF hiStep, intervalIntegral.integral_div,
        intervalIntegral.integral_div, hdiff, integral_phaseStep ha ht]

/-- The projected integral is bounded above by the positive prefix density plus the contribution
of zero. -/
theorem phaseDensity_integral_le {S : AddSubmonoid ℕ} {n x : ℕ} {t : ℝ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) (ht : 0 ≤ t) :
    (∫ z in 0..t, phaseDensity S n x z) ≤ prefixDensity S n t + 1 / (n : ℝ) := by
  let a := (x : ℝ) / n
  have ha : 0 < a := div_pos (by exact_mod_cast hx₀) (by exact_mod_cast hn)
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hF : Monotone (prefixDensity S n) := fun _ _ h => Shared.prefixDensity_mono S n h
  have havg : (∫ z in (t - a)..t, prefixDensity S n z) / a ≤ prefixDensity S n t := by
    apply (div_le_iff₀ ha).mpr
    calc
      _ ≤ ∫ _ in (t - a)..t, prefixDensity S n t :=
        intervalIntegral.integral_mono_on (by linarith) hF.intervalIntegrable
          intervalIntegrable_const (fun _ hz => hF hz.2)
      _ = prefixDensity S n t * a := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul, mul_comm]
  have hzero : min t a / (x : ℝ) ≤ 1 / (n : ℝ) := by
    calc
      _ ≤ a / (x : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) hx'.le
      _ = _ := by dsimp [a]; field_simp
  rw [phaseDensity_integral_eq hn hx hx₀ ht]
  exact add_le_add havg hzero

end Erdos361
