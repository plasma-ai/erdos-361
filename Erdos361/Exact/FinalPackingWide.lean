module

public import Erdos361.Exact.FinalPackingArms
public import Erdos361.UpperBound.Rows.Row24.X7Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Numerical upper packing bounds for the wide and unit donors

The wide branch and the unit branches of index two or three all satisfy
`3p ≤ s - 4a`. The unreflected trim already excludes the first deficit
and two of the upper arms. The two remaining arms use the donor top.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24Signed

variable {s a p b d f : ℝ}

set_option maxHeartbeats 1000000 in
private theorem x7_wide_ends :
    x7ReduceCells.all (fun c => [c.sLo, c.sHi].all fun s =>
      decide (19 / 20 * s - 503 / 1600 ≤ c.aHiConst + c.aHiSlope * s)) = true := by
  decide +kernel

/-- A common affine lower bound on all the upper edges of the X7 strips. -/
private theorem x7_wide_floor (habove : AboveX7 a s) : 19 / 20 * s - 503 / 1600 < a := by
  obtain ⟨c, hc, hlo, hhi, hlt⟩ := habove
  have hend (t : ℚ) (ht : t ∈ [c.sLo, c.sHi]) :
      19 / 20 * (t : ℝ) - 503 / 1600 ≤ (c.aHiConst : ℝ) + c.aHiSlope * (t : ℝ) := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp x7_wide_ends c hc) t ht
    have hcast := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
    push_cast at hcast
    exact hcast
  change (c.aHiConst : ℝ) + c.aHiSlope * s < a at hlt
  rcases le_total (19 / 20 : ℝ) c.aHiSlope with h | h
  · linarith only [hend c.sLo (by simp), hlt, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlo)]
  · linarith only [hend c.sHi (by simp), hlt, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hhi)]

private theorem trim_alternatives (s a b : ℝ) :
    packingTrimCost s a b ≤ packingTrim s a / 2 ∨
      packingTrimCost s a b ≤ 3 * packingTrim s a / 4 - (b - (1 - 2 * s)) / 2 := by
  dsimp only [packingTrimCost]
  split
  · rcases max_choice (packingTrim s a / 2)
      (3 * packingTrim s a / 4 - (b - (1 - 2 * s)) / 2) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  · exact Or.inr (by linarith)

set_option maxHeartbeats 3000000 in
/-- Neither the wide branch nor a unit donor of index two or three reaches the target. -/
theorem final_packing_wide (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (_haMax : a ≤ 27 / 250) (habove : AboveX7 a s)
    (hp : (5 * s - 1) / 11 - a ≤ p)
    (hb : UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) p False False b)
    (hd : FinalDeficit s a p d) (hf : FinalArm s a p f)
    (hscore : (5 * s - 1) / 11 ≤ 13 * p / 16 + 3 * (a + d) / 4 + 3 * f / 16 +
      packingTrimCost s a b) : False := by
  have ha := x7_wide_floor habove
  have h₃ : 3 * p ≤ s - 4 * a := by
    cases hb <;> first | contradiction | linarith
  -- The second deficit now dominates zero.
  have hd' : d = (2 * (s - 4 * a) - 9 * p) / 9 ∨ d ≤ (4 * (s - 4 * a) - 11 * p) / 33 := by
    rcases hd with h | h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr h.le
  have htrim := packingTrimCost_le s a b
  dsimp only [FinalArm] at hf
  -- Without the trim every arm falls strictly short.
  have hε : packingTrim s a = 3 * s - 1 - 3 * a := by
    rcases max_choice 0 (3 * s - 1 - 3 * a) with h | h
    · rw [packingTrim, h] at htrim
      rcases hd' with h | h <;> rcases hf with hf | ⟨hf, hc⟩ | ⟨hf, hc⟩ | ⟨hf, hc⟩ <;>
        exfalso <;> linarith
    · exact h
  rw [hε] at htrim
  rcases hd' with h | h
  · rcases hf with hf | ⟨hf, hc⟩ | ⟨hf, hc⟩ | ⟨hf, hc⟩ <;> linarith
  -- Only the period and order-seventeen arms need the reflected trim.
  have ht := trim_alternatives s a b
  rw [hε] at ht
  rcases hf with hf | ⟨hf, hc⟩ | ⟨hf, hc⟩ | ⟨hf, hc⟩
  · cases hb <;> first | contradiction | (rcases ht with ht | ht <;> linarith)
  · linarith
  · linarith
  · rcases ht with ht | ht
    · linarith
    · cases hb <;> first | contradiction | linarith

end Erdos361.Reciprocal
