module

public import Erdos361.Certificates.Row24UpperPacking.Cells
public import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The strict unit support test on the upper packing cells -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Row24UpperPacking
open Certificates.Row24Signed (least cutoff)

private def unitTest (c : Cell) : Bool :=
  c.unitSurplus || (decide (c.s₀ < c.s₁) &&
    c.cornersOK (((cutoff.smul 95).sub (least.smul 119)).sub (.const (29 + 1 / 100000000))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem unit_cells : cells.all unitTest = true := by
  decide +kernel

/-- The short support threshold is strictly smaller than the available donor floor
in every cell requiring the unit deficit and five-slot surplus to vanish. -/
theorem final_packing_unit_test {a s : ℝ} {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s)
    (hu : c.unitSurplus = false) :
    10 * (1 - 9 * a - 2 * ((5 * s - 1) / 11 - a)) / 189 < (5 * s - 1) / 11 - a := by
  have h := List.all_eq_true.mp unit_cells c hc
  simp only [unitTest, hu, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  have htest := corners_sound hbox h.1 h.2
  norm_num [packingPoint] at htest
  linarith


end Erdos361.Reciprocal
