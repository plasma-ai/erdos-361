module

public import Erdos361.UpperBound.General.RankBreakpoints
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Row 5 integral rank ceiling

The full caps use the arity-five floor above normalized rank `2/13`.
The truncated caps use three repeat thresholds. -/

@[expose] public section

open MeasureTheory Set

namespace Erdos361.Row5

/-- The proper-divisor checks place the arity-five threshold at or below `2/13`. -/
private theorem fiveBreakpoint : classRankBreakpoint 105 201 399 5 ≤ 2 / 13 := by
  have hfinite : ProperRankBreakpointsOK 105 399 5 (2 / 13) := by
    unfold ProperRankBreakpointsOK
    decide +kernel
  unfold classRankBreakpoint rankBreakpointCandidates
  apply Finset.max'_le
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · norm_num
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hd, ho, hnd⟩ := Finset.mem_filter.mp hd
    exact hfinite d hd ho hnd

/-- The integral ceiling holds on the entire normalized rank interval. -/
theorem pairCapLargeEnvelope {lo : ℝ} (hlo : 1 / 24 ≤ lo)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (5 / 18)) :
    (59 / 140 - lo) / 201 +
    (∫ t in 0..z, (59 / 140 - classRankStep 105 201 399 40 lo (1 - (1 / 2 - lo)) t)) +
    (5 / 9 - 2 * z) * (59 / 140 - (1 - (1 / 2 - lo)) / 2) ≤ 1 / 10 := by
  let f (t : ℝ) := 59 / 140 - classRankStep 105 201 399 40 lo (1 - (1 / 2 - lo)) t
  have hf : Antitone f := fun _ _ h =>
    sub_le_sub_left (classRankStep_monotone 105 201 399 40 _ _ h) _
  have hfloor (t : ℝ) : f t ≤ 59 / 140 - 1 / 24 := by
    have hbase : lo ≤ classRankStep 105 201 399 40 lo (1 - (1 / 2 - lo)) t :=
      Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    dsimp [f]
    linarith
  have hfive (t : ℝ) (ht : 2 / 13 ≤ t) : f t ≤ 59 / 140 - (1 / 2 + 1 / 24) / 5 := by
    have hθ₀ : (classRankBreakpoint 105 201 399 5 : ℝ) ≤ 2 / 13 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr fiveBreakpoint
    have hθ := hθ₀.trans ht
    have hbase : (1 - (1 / 2 - lo)) / 5 ≤
        classRankStep 105 201 399 40 lo (1 - (1 / 2 - lo)) t := by
      apply Finset.le_max' (rankStepCandidates 105 201 399 40 lo (1 - (1 / 2 - lo)) t)
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨by norm_num, hθ⟩))
    dsimp [f]
    linarith
  have hfirst (y : ℝ) (hy : 0 ≤ y) : (∫ t in 0..y, f t) ≤ y * (59 / 140 - 1 / 24) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hy hf.intervalIntegrable
      (intervalIntegrable_const (c := (59 / 140 - 1 / 24 : ℝ))) (fun t _ => hfloor t)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using h
  have hpaired := mul_le_mul_of_nonneg_left
    (show 59 / 140 - (1 - (1 / 2 - lo)) / 2 ≤ 59 / 140 - (1 / 2 + 1 / 24) / 2 by linarith)
    (show 0 ≤ 5 / 9 - 2 * z by linarith [hz.2])
  change (59 / 140 - lo) / 201 + (∫ t in 0..z, f t) +
    (5 / 9 - 2 * z) * (59 / 140 - (1 - (1 / 2 - lo)) / 2) ≤ 1 / 10
  rcases le_total z (2 / 13) with h | h
  · linarith [hfirst z hz.1]
  · have hsecond := intervalIntegral.integral_mono_on (μ := volume) h hf.intervalIntegrable
      (intervalIntegrable_const (c := (59 / 140 - (1 / 2 + 1 / 24) / 5 : ℝ)))
      (fun t ht => hfive t ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsecond
    have hsplit : (∫ t in 0..(2 / 13 : ℝ), f t) + (∫ t in (2 / 13 : ℝ)..z, f t) =
        (∫ t in 0..z, f t) :=
      intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
    rw [← hsplit]
    linarith [hfirst (2 / 13) (by norm_num), hz.2]

private theorem smallBreakpoint {k : ℕ} {θ : ℚ} (hfinite : ProperRankBreakpointsOK 4620 399 k θ)
    (hlarge : 1 / (2 * (k : ℚ)) + 1 / 201 ≤ θ) : classRankBreakpoint 4620 201 399 k ≤ θ :=
  classRankBreakpoint_le hfinite hlarge

private theorem smallBreakpointFour : classRankBreakpoint 4620 201 399 4 ≤ 3 / 19 :=
  smallBreakpoint (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

private theorem smallBreakpointSix : classRankBreakpoint 4620 201 399 6 ≤ 2 / 17 :=
  smallBreakpoint (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

private theorem smallBreakpointEight : classRankBreakpoint 4620 201 399 8 ≤ 1 / 9 :=
  smallBreakpoint (by unfold ProperRankBreakpointsOK; decide +kernel) (by norm_num)

/-- In both small-scale cells, three repeat arities suffice for the large-order envelope. -/
theorem pairCapLargeSmallEnvelope {lo C : ℝ}
    (hcell : (lo = 21 / 5000 ∧ C = 9 / 20) ∨ (lo = 1 / 100 ∧ C = 23 / 50))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (5 / 18)) :
    (59 / 140 - lo) / 201 +
    (∫ t in 0..z, (59 / 140 - classRankStep 4620 201 399 8 lo (1 - C) t)) +
    (5 / 9 - 2 * z) * (59 / 140 - (1 - C) / 2) ≤ 1 / 10 := by
  let f (t : ℝ) := 59 / 140 - classRankStep 4620 201 399 8 lo (1 - C) t
  have hf : Antitone f := fun _ _ h =>
    sub_le_sub_left (classRankStep_monotone 4620 201 399 8 _ _ h) _
  have hbase (x : ℝ) : lo ≤ classRankStep 4620 201 399 8 lo (1 - C) x :=
    Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hfirst {t : ℝ} (ht : 0 ≤ t) : (∫ x in 0..t, f x) ≤ t * (59 / 140 - lo) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht hf.intervalIntegrable
      (intervalIntegrable_const (c := (59 / 140 - lo : ℝ))) (fun x _ => sub_le_sub_left (hbase x) _)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using h
  have hstep {k : ℕ} {b t : ℝ} (hk : k ∈ Finset.Icc 2 8)
      (hkθ : (classRankBreakpoint 4620 201 399 k : ℝ) ≤ b) (ht : b ≤ t) :
      (∫ x in b..t, f x) ≤ (t - b) * (59 / 140 - (1 - C) / k) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ht hf.intervalIntegrable
      (intervalIntegrable_const (c := (59 / 140 - (1 - C) / (k : ℝ) : ℝ))) fun x hx => by
        apply sub_le_sub_left
        apply Finset.le_max' (rankStepCandidates 4620 201 399 8 lo (1 - C) x)
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨hk, hkθ.trans hx.1⟩))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hEight {t : ℝ} (ht : 1 / 9 ≤ t) := hstep (k := 8) (b := 1 / 9) (by decide)
    (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr smallBreakpointEight) ht
  have hSix {t : ℝ} (ht : 2 / 17 ≤ t) := hstep (k := 6) (b := 2 / 17) (by decide)
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr smallBreakpointSix) ht
  have hFour {t : ℝ} (ht : 3 / 19 ≤ t) := hstep (k := 4) (b := 3 / 19) (by decide)
    (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr smallBreakpointFour) ht
  have hadd (x y : ℝ) : (∫ t in 0..x, f t) + (∫ t in x..y, f t) = (∫ t in 0..y, f t) :=
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  change (59 / 140 - lo) / 201 + (∫ t in 0..z, f t) +
    (5 / 9 - 2 * z) * (59 / 140 - (1 - C) / 2) ≤ 1 / 10
  rcases le_total z (1 / 9) with h₈ | h₈
  · have h₁ := hfirst hz.1
    rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h₁ ⊢ <;> linarith only [h₁, h₈, hz.1]
  have h₁ := hfirst (t := 1 / 9) (by norm_num)
  rcases le_total z (2 / 17) with h₆ | h₆
  · have h₂ := hEight h₈
    have hsum := hadd (1 / 9) z
    rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h₁ h₂ ⊢ <;>
      linarith only [h₁, h₂, hsum, h₈, h₆]
  have h₂ := hEight (t := 2 / 17) (by norm_num)
  have hsum₁ := hadd (1 / 9) (2 / 17)
  rcases le_total z (3 / 19) with h₄ | h₄
  · have h₃ := hSix h₆
    have hsum₂ := hadd (2 / 17) z
    rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h₁ h₂ h₃ ⊢ <;>
      linarith only [h₁, h₂, h₃, hsum₁, hsum₂, h₆, h₄]
  have h₃ := hSix (t := 3 / 19) (by norm_num)
  have h₄' := hFour h₄
  have hsum₂ := hadd (2 / 17) (3 / 19)
  have hsum₃ := hadd (3 / 19) z
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at h₁ h₂ h₃ h₄' ⊢ <;>
    linarith only [h₁, h₂, h₃, h₄', hsum₁, hsum₂, hsum₃, h₄, hz.2]

end Erdos361.Row5
