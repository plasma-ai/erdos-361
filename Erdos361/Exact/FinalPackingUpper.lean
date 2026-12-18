module

public import Erdos361.Exact.FinalPackingUpperFloor
public import Erdos361.UpperBound.Rows.Row24.X7Cover
import Erdos361.Exact.FinalPackingHole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The short-prefix bounds above the X7 reduction -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

set_option maxHeartbeats 1000000 in
private theorem x7_lower_ends :
    x7ReduceCells.all (fun c => decide
      (0 ≤ c.aHiSlope ∧ 99 / 1000 ≤ c.aHiConst + c.aHiSlope * c.sLo)) = true := by
  decide +kernel

/-- Every upper edge of the X7 reduction is increasing and starts above this scale. -/
theorem final_packing_upper_scale (habove : AboveX7 a s) : 99 / 1000 < a := by
  obtain ⟨c, hc, hlo, -, hlt⟩ := habove
  have h := of_decide_eq_true (List.all_eq_true.mp x7_lower_ends c hc)
  have h₀ : (0 : ℝ) ≤ c.aHiSlope := by exact_mod_cast h.1
  have h₁ : (99 : ℝ) / 1000 ≤ (c.aHiConst : ℝ) + c.aHiSlope * (c.sLo : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr h.2
    push_cast at hcast
    exact hcast
  change (c.aHiConst : ℝ) + c.aHiSlope * s < a at hlt
  exact (h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlo h₀) _)).trans_lt hlt

/-- The open gap and the two donor inequalities hold up to the lower end of the gap. -/
theorem final_packing_upper_floor (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (ha₁ : a ≤ (24 * s - 7) / 33)
    (heq : P s = (5 * s - 1) / 11) (habove : AboveX7 a s) :
    99 / 1000 < a ∧ P ((24 * s - 7) / 33) = P ((5 * s - 1) / 11) ∧
    (5 * s - 1) / 11 - a ≤ P (s - 3 * a) ∧ (s - 4 * a) / 8 < (5 * s - 1) / 11 - a := by
  have ha := final_packing_upper_scale habove
  have hgap := final_packing_hole hP h420 hs₀ hs₁.le heq (by linarith)
  exact ⟨ha, hgap, final_packing_upper_floor_of_gap hP h420 hs₀ hs₁ (by linarith) ha₁ heq hgap⟩


end Erdos361.Reciprocal
