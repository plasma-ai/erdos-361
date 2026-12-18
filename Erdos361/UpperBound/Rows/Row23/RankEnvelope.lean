module

public import Erdos361.UpperBound.General.RankBreakpoints
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The integral rank envelope on the Row 23 ramp -/

@[expose] public section

open MeasureTheory Set

namespace Erdos361.Row23

private theorem breakpointEight : classRankBreakpoint 420 201 399 8 ≤ 1 / 9 :=
  classRankBreakpoint_le (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

private theorem breakpointSix : classRankBreakpoint 420 201 399 6 ≤ 2 / 17 :=
  classRankBreakpoint_le (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

private theorem breakpointFive : classRankBreakpoint 420 201 399 5 ≤ 2 / 13 :=
  classRankBreakpoint_le (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

private theorem breakpointFour : classRankBreakpoint 420 201 399 4 ≤ 2 / 11 :=
  classRankBreakpoint_le (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

private noncomputable def rampEnvelope (s z : ℝ) : ℝ :=
  (s - 17 / 2000) / 201 +
    (∫ t in 0..z, (s - classRankStep 420 201 399 8 (17 / 2000) (27 / 50) t)) +
    (5 / 9 - 2 * z) * (s - 27 / 100)

private theorem rampEnvelope_le_at_endpoint {s z : ℝ}
    (hs : s = 21 / 50 ∨ s = 71 / 168) (hz : z ∈ Icc (0 : ℝ) (5 / 18)) :
    rampEnvelope s z ≤ (5 * s - 1) / 11 := by
  let f (t : ℝ) := s - classRankStep 420 201 399 8 (17 / 2000) (27 / 50) t
  have hf : Antitone f := fun _ _ ht =>
    sub_le_sub_left (classRankStep_monotone 420 201 399 8 _ _ ht) _
  have hfloor (t : ℝ) : 17 / 2000 ≤ classRankStep 420 201 399 8 (17 / 2000) (27 / 50) t :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hfirst {t : ℝ} (ht : 0 ≤ t) : (∫ x in 0..t, f x) ≤ t * (s - 17 / 2000) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht hf.intervalIntegrable
      (intervalIntegrable_const (c := s - 17 / 2000)) fun x _ => sub_le_sub_left (hfloor x) _
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using h
  have hstep {k : ℕ} {b t : ℝ} (hk : k ∈ Finset.Icc 2 8)
      (hkθ : (classRankBreakpoint 420 201 399 k : ℝ) ≤ b) (ht : b ≤ t) :
      (∫ x in b..t, f x) ≤ (t - b) * (s - (27 / 50) / (k : ℝ)) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht hf.intervalIntegrable
      (intervalIntegrable_const (c := s - (27 / 50) / (k : ℝ))) fun x hx => by
        apply sub_le_sub_left
        apply Finset.le_max' (rankStepCandidates 420 201 399 8 (17 / 2000) (27 / 50) x)
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨hk, hkθ.trans hx.1⟩))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hEight {t : ℝ} (ht : 1 / 9 ≤ t) := hstep (k := 8) (b := 1 / 9) (by decide)
    (by simpa using (Rat.cast_le (K := ℝ).mpr breakpointEight)) ht
  have hSix {t : ℝ} (ht : 2 / 17 ≤ t) := hstep (k := 6) (b := 2 / 17) (by decide)
    (by simpa using (Rat.cast_le (K := ℝ).mpr breakpointSix)) ht
  have hFive {t : ℝ} (ht : 2 / 13 ≤ t) := hstep (k := 5) (b := 2 / 13) (by decide)
    (by simpa using (Rat.cast_le (K := ℝ).mpr breakpointFive)) ht
  have hFour {t : ℝ} (ht : 2 / 11 ≤ t) := hstep (k := 4) (b := 2 / 11) (by decide)
    (by simpa using (Rat.cast_le (K := ℝ).mpr breakpointFour)) ht
  have hadd (x y : ℝ) : (∫ t in 0..x, f t) + (∫ t in x..y, f t) = (∫ t in 0..y, f t) :=
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  change (s - 17 / 2000) / 201 + (∫ t in 0..z, f t) +
    (5 / 9 - 2 * z) * (s - 27 / 100) ≤ (5 * s - 1) / 11
  rcases le_total z (1 / 9) with h₈ | h₈
  · have h₀ := hfirst hz.1
    rcases hs with rfl | rfl <;> norm_num at h₀ ⊢ <;> linarith only [h₀, h₈, hz.1]
  have h₀ := hfirst (t := 1 / 9) (by norm_num)
  rcases le_total z (2 / 17) with h₆ | h₆
  · have h₁ := hEight h₈
    have hsum := hadd (1 / 9) z
    rcases hs with rfl | rfl <;> norm_num at h₀ h₁ ⊢ <;> linarith only [h₀, h₁, hsum, h₈, h₆]
  have h₁ := hEight (t := 2 / 17) (by norm_num)
  have hsum₁ := hadd (1 / 9) (2 / 17)
  rcases le_total z (2 / 13) with h₅ | h₅
  · have h₂ := hSix h₆
    have hsum := hadd (2 / 17) z
    rcases hs with rfl | rfl <;> norm_num at h₀ h₁ h₂ ⊢ <;> linarith only [h₀, h₁, h₂, hsum₁, hsum, h₆, h₅]
  have h₂ := hSix (t := 2 / 13) (by norm_num)
  have hsum₂ := hadd (2 / 17) (2 / 13)
  rcases le_total z (2 / 11) with h₄ | h₄
  · have h₃ := hFive h₅
    have hsum := hadd (2 / 13) z
    rcases hs with rfl | rfl <;> norm_num at h₀ h₁ h₂ h₃ ⊢ <;>
      linarith only [h₀, h₁, h₂, h₃, hsum₁, hsum₂, hsum, h₅, h₄]
  have h₃ := hFive (t := 2 / 11) (by norm_num)
  have h₄' := hFour h₄
  have hsum₃ := hadd (2 / 13) (2 / 11)
  have hsum := hadd (2 / 11) z
  rcases hs with rfl | rfl <;> norm_num at h₀ h₁ h₂ h₃ h₄' ⊢ <;>
    linarith only [h₀, h₁, h₂, h₃, h₄', hsum₁, hsum₂, hsum₃, hsum, h₄, hz.2]

/-- Four repeat thresholds suffice for the large-order receiver throughout the ramp. -/
theorem rampEnvelope_le {s z : ℝ} (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    (hz : z ∈ Icc (0 : ℝ) (5 / 18)) :
    (s - 17 / 2000) / 201 +
      (∫ t in 0..z, (s - classRankStep 420 201 399 8 (17 / 2000) (27 / 50) t)) +
      (5 / 9 - 2 * z) * (s - 27 / 100) ≤ (5 * s - 1) / 11 := by
  change rampEnvelope s z ≤ _
  let G := classRankStep 420 201 399 8 (17 / 2000) (27 / 50)
  have hG : Monotone G := classRankStep_monotone _ _ _ _ _ _
  have hvalue (x : ℝ) :
      rampEnvelope x z = (x - 17 / 2000) / 201 + (z * x - ∫ t in 0..z, G t) +
        (5 / 9 - 2 * z) * (x - 27 / 100) := by
    change (x - 17 / 2000) / 201 + (∫ t in 0..z, (x - G t)) +
      (5 / 9 - 2 * z) * (x - 27 / 100) = _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hG.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := Certificates.T7Windows.exists_mix hs₀ hs₁
  have hmix : rampEnvelope s z = θ * rampEnvelope (21 / 50) z + (1 - θ) * rampEnvelope (71 / 168) z := by
    rw [hvalue s, hvalue (21 / 50), hvalue (71 / 168), hθ]
    ring
  have h₀ := rampEnvelope_le_at_endpoint (s := 21 / 50) (Or.inl rfl) hz
  have h₁ := rampEnvelope_le_at_endpoint (s := 71 / 168) (Or.inr rfl) hz
  rw [hmix, hθ]
  nlinarith only [mul_le_mul_of_nonneg_left h₀ hθ₀, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ₁)]

end Erdos361.Row23
