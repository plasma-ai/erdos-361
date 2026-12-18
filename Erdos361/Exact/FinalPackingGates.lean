module

public import Erdos361.UpperBound.Rows.Row24.UpperPackingModes
public import Erdos361.UpperBound.Rows.Row24.X7Cover
import Erdos361.Exact.FinalPackingUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Upper packing gates at equality

The five-slot budget holds along the upper edge of each X7 strip,
hence everywhere above it. That budget gives strict order-eight
comparisons for both trims, including where the least scale equals β.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

variable {a s : ℝ}

set_option maxHeartbeats 1000000 in
private theorem x7_budget_ends :
    x7ReduceCells.all (fun c => [c.sLo, c.sHi].all fun s =>
      decide (5 * s ≤ 1 + 12 * (c.aHiConst + c.aHiSlope * s))) = true := by
  decide +kernel

/-- The slope determines which endpoint gives the tightest budget. -/
private theorem x7_budget (habove : AboveX7 a s) : 5 * s ≤ 1 + 12 * a := by
  obtain ⟨c, hc, hlo, hhi, hlt⟩ := habove
  have hend (t : ℚ) (ht : t ∈ [c.sLo, c.sHi]) :
      5 * (t : ℝ) ≤ 1 + 12 * ((c.aHiConst : ℝ) + c.aHiSlope * (t : ℝ)) := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp x7_budget_ends c hc) t ht
    have hcast := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
    push_cast at hcast
    exact hcast
  change (c.aHiConst : ℝ) + c.aHiSlope * s < a at hlt
  rcases le_total (5 : ℝ) (12 * c.aHiSlope) with h | h
  · linarith only [hend c.sLo (by simp), hlt, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlo)]
  · linarith only [hend c.sHi (by simp), hlt, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hhi)]

/-- The gates used by the repeated triples and the five-slot estimate. -/
theorem final_packing_gates (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250) (habove : AboveX7 a s) :
    UpperPackingGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) ∧
    ∀ t, t = s - packingTrim s a ∨ t = s - packingTrim s a / 2 →
      (t - a) / 8 + 2 * (max (t - 1 / 4) (1 / 4 - a) / 8) + s - t < (5 * s - 1) / 11 := by
  have ha := final_packing_upper_scale habove
  have hbudget := x7_budget habove
  have hW : 0 ≤ s - 4 * a := by linarith only [hs₀, haMax]
  have hW₈ : (s - 4 * a) / 8 ≤ (5 * s - 1) / 11 - a := by linarith
  have hε₀ : 0 ≤ packingTrim s a := le_max_left _ _
  have hε : packingTrim s a ≤ 1 / 25 := max_le (by norm_num) (by linarith)
  have h₈ (t : ℝ) (ht : t = s - packingTrim s a ∨ t = s - packingTrim s a / 2) :
      (t - a) / 8 + 2 * (max (t - 1 / 4) (1 / 4 - a) / 8) + s - t < (5 * s - 1) / 11 := by
    have ht' : s - packingTrim s a ≤ t := by rcases ht with rfl | rfl <;> linarith
    unfold packingTrim at ht'
    rcases max_choice 0 (3 * s - 1 - 3 * a) with h | h <;> rw [h] at ht'
    all_goals
      rcases max_choice (t - 1 / 4) (1 / 4 - a) with h | h <;> rw [h] <;>
        linarith only [hs₀, hs₁, hbudget, ht']
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, haβ, by linarith,
    by linarith, by linarith, hW₈, upperPacking_largeGate hs₀ hs₁ ha.le hW hW₈,
    ?_, fun t ht => (h₈ t ht).le⟩, h₈⟩
  intro t ht
  rcases ht with rfl | rfl <;> apply le_max_of_le_left <;> linarith

end Erdos361.Reciprocal
