module

public import Erdos361.UpperBound.Rows.Row26.GateLarge
public import Erdos361.Certificates.Row26Doubled.Ordinary
import Erdos361.Certificates.Row26Doubled.OrdinaryData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: ordinary quotients in the moving doubled gate

At the 129 odd orders `e < 301` outside the divisors of `4620` and the exceptional orders
`9, 13, 17, 19, 25, 27, 45`, the repeated-rank floors and the paired floor bound the width sum
through `7/23` by `e · 3/55` (`Erdos361/Certificates/Row26Doubled/Ordinary.lean`). This is the
model of anchor A15's `ordinary_doubled_rank_width_cap` (`Anchors/A15/DoubledOrdinary.lean`).
-/

@[expose] public section

namespace Erdos361.Row26

open A15 Certificates.Row26Doubled

/-- The width denominator is positive. -/
theorem unitScale_pos : (0 : ℝ) < unitScale := by norm_num [unitScale]

/-- The cutoff `7/23` in units of `1/Q`. -/
theorem cutoffUnits_cast : (cutoffUnits : ℝ) = unitScale * (7 / 23) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (by decide +kernel : cutoffUnits * 23 = unitScale * 7)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- The minimum `133/5720` in units of `1/Q`. -/
theorem minimumUnits_cast : (minimumUnits : ℝ) = unitScale * (133 / 5720) := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (by decide +kernel : minimumUnits * 5720 = unitScale * 133)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- The word-cost floor `2993/5720` in units of `1/Q`. -/
theorem budgetUnits_cast : (budgetUnits : ℝ) = unitScale * (2993 / 5720) := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (by decide +kernel : budgetUnits * 5720 = unitScale * 2993)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- The benchmark `3/55` in units of `1/Q`. -/
theorem capUnits_cast : (capUnits : ℝ) = unitScale * (3 / 55) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (by decide +kernel : capUnits * 55 = unitScale * 3)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

private theorem zero_width_units :
    (7 / 23 - 133 / 5720 : ℝ) = (widthUnits 0 : ℝ) / unitScale := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (by decide +kernel : widthUnits 0 * 131560 = unitScale * 36981)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [eq_div_iff unitScale_pos.ne']
  linarith only [h]

private theorem repeated_width_units {h : ℕ} (hh : 0 < h) (hmax : h ≤ 22) :
    (7 / 23 - (2993 / 5720) / h : ℝ) ≤ (widthUnits h : ℝ) / unitScale := by
  rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl | h2
  · have hw : (0 : ℝ) ≤ (widthUnits 1 : ℝ) / unitScale := by positivity
    norm_num at hw ⊢
    linarith only [hw]
  · have hR := congrArg (Nat.cast : ℕ → ℝ) (widthUnits_mul h2 hmax)
    simp only [Nat.cast_mul, Nat.cast_add] at hR
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    have hdiv : (2993 / 5720 : ℝ) / h * h = 2993 / 5720 := div_mul_cancel₀ _ hhR.ne'
    rw [cutoffUnits_cast, budgetUnits_cast] at hR
    rw [le_div_iff₀ unitScale_pos]
    refine le_of_eq (mul_right_cancel₀ hhR.ne' ?_)
    linear_combination (-1 : ℝ) * hR - (unitScale : ℝ) * hdiv

/-- The checked integer budget bounds the width sum at every occupied cardinality. -/
theorem ordinary_mixedRankWidthCap {e : ℕ} (he : e ∈ ordinaryOrders) :
    MixedRankWidthCap (7 / 23) (3 / 55) e := by
  intro hodd m first hm hmin _ hword
  have he₀ : 0 < e := by obtain ⟨k, hk⟩ := hodd; omega
  have hpair := fun j hj k hk hjk => hword.paired (j := j) (k := k) hodd hj hk hjk
  let r := min m ((e - 1) / 2 - m)
  have hrm : r ≤ m := min_le_left _ _
  have hsamples (j : ℕ) (hj : j ∈ Finset.Icc 1 r) :
      7 / 23 - first j ≤ (widthUnits (repetitions e j) : ℝ) / unitScale := by
    have hjb := Finset.mem_Icc.mp hj
    have hj' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hrm⟩
    by_cases hz : repetitions e j = 0
    · rw [hz, ← zero_width_units]
      linarith only [hmin j hj']
    · have hpos := Nat.pos_of_ne_zero hz
      have hf := hword.repeated hj' hpos fun d hd₁ hd h4620 =>
        repetitions_hit he₀ hd₁ hd h4620 hpos
      exact (sub_le_sub_left hf _).trans (repeated_width_units hpos (repetitions_le e j))
  have hsmall : ∑ j ∈ Finset.Icc 1 r, ((7 / 23 : ℝ) - first j) ≤
      ((∑ j ∈ Finset.Icc 1 r, widthUnits (repetitions e j) : ℕ) : ℝ) / unitScale := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum hsamples
  have hpaired : ∑ j ∈ Finset.Ioc r m, ((7 / 23 : ℝ) - first j) ≤
      (((m - r) * widthUnits 2 : ℕ) : ℝ) / unitScale := by
    have hp := paired_width_sum (c := 7 / 23) (r := r) hodd hm rfl hpair
    have h2 := repeated_width_units (h := 2) (by decide) (by decide)
    rw [Nat.cast_mul, mul_div_assoc]
    exact hp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg _))
  have hsplit : Finset.Icc 1 r ∪ Finset.Ioc r m = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]
  refine (add_le_add zero_width_units.le (add_le_add hsmall hpaired)).trans ?_
  rw [← add_div, ← add_div]
  apply (div_le_iff₀ unitScale_pos).mpr
  have hc := census_of_check (ordinary_ok e he) hm
  change widthUnits 0 + ∑ j ∈ Finset.Icc 1 r, widthUnits (repetitions e j) +
    (m - r) * widthUnits 2 ≤ e * capUnits at hc
  have hR : (widthUnits 0 : ℝ) +
      ((∑ j ∈ Finset.Icc 1 r, widthUnits (repetitions e j) : ℕ) : ℝ) +
      (((m - r) * widthUnits 2 : ℕ) : ℝ) ≤ (e : ℝ) * capUnits := by exact_mod_cast hc
  rw [capUnits_cast] at hR
  linarith only [hR]

/-- **Ordinary orders.** The prefix through `7/23` is at most `3/55` at every contracted
doubled quotient of an ordinary order. -/
theorem ordinary_tailCap {e : ℕ} (he : e ∈ ordinaryOrders) : TailCap (7 / 23) (3 / 55) e :=
  tailCap_of_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num)
    (ordinary_mixedRankWidthCap he)

end Erdos361.Row26
