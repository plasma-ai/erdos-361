module

public import Erdos361.CircleGridLabel
public import Erdos361.PhaseArcBins
public import Erdos361.ArcReduction
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos361

open scoped ComplexConjugate

/-- Evaluate a grid point on a finite cyclic orbit using its standard representative. -/
theorem circleRep_toAddCircle {n : ℕ} [NeZero n] (x : ZMod n) :
    circleRep (ZMod.toAddCircle x) = (x.val : ℝ) / n := by
  rw [ZMod.toAddCircle_apply]
  apply circleRep_coe
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast x.val_lt)⟩

/-- Interior labels on the first coordinate are exactly the integer grid cells
used in the reduction from subset sums to modular equations. -/
theorem circleGridLabel_zmod_open_iff {H n : ℕ} [NeZero H] [NeZero n] (x : ZMod n) (j : Fin H) :
    circleGridLabel H (ZMod.toAddCircle x) = (j, false) ↔ InGridCell n j x.val := by
  rw [circleGridLabel_eq_open_iff, circleRep_toAddCircle, ← mul_div_assoc]
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [lt_div_iff₀ hn, div_lt_iff₀ hn]
  unfold InGridCell
  exact_mod_cast Iff.rfl

/-- The phase representative attached to either a singleton or its following open arc. -/
noncomputable def circleGridCenter (H : ℕ) (j : Fin H × Bool) : ℂ :=
  phaseWave ((j.1.val : ℝ) / H)

@[simp] theorem norm_circleGridCenter (H : ℕ) (j : Fin H × Bool) : ‖circleGridCenter H j‖ = 1 :=
  norm_phaseWave _

/-- Each cell has diameter at most its arc length under the unit-circle character. -/
theorem norm_phase_sub_circleGridCenter_lt (H : ℕ) [NeZero H] (z : UnitAddCircle) :
    ‖(AddCircle.toCircle z : ℂ) - circleGridCenter H (circleGridLabel H z)‖ < 2 * Real.pi / H := by
  have hphase : (AddCircle.toCircle z : ℂ) = phaseWave (circleRep z) := by
    nth_rw 1 [← coe_circleRep z]
    rw [AddCircle.toCircle_apply_mk, phaseWave, div_one]
  rw [hphase, circleGridCenter]
  apply (norm_phaseWave_sub_le _ _).trans_lt
  have hH : (0 : ℝ) < H := by exact_mod_cast NeZero.pos H
  let t := circleRep z
  let k := ⌊H * t⌋₊
  change 2 * Real.pi * |t - (k : ℝ) / H| < _
  have hlo : (k : ℝ) / H ≤ t := (div_le_iff₀ hH).mpr (by
    simpa [k, mul_comm] using Nat.floor_le (mul_nonneg hH.le (circleRep_mem z).1))
  have hhi : t - (k : ℝ) / H < 1 / H := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hH]
    simpa [k, mul_comm, add_comm] using Nat.lt_floor_add_one ((H : ℝ) * t)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  simpa only [mul_one_div] using mul_lt_mul_of_pos_left hhi (by positivity : 0 < 2 * Real.pi)

/-- The conjugate center gives the negative Fourier character convention at each
frequency, with the same error bound in every finite cyclic group. -/
theorem norm_character_sub_circleGridCenter_lt (H : ℕ) [NeZero H] {n : ℕ} [NeZero n]
    (r x : ZMod n) :
    ‖ZMod.stdAddChar (-(x * r)) - conj (circleGridCenter H (circleGridLabel H (ZMod.toAddCircle (r * x))))‖
      < 2 * Real.pi / H := by
  rw [mul_comm x r, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    ← map_sub, Complex.norm_conj]
  exact norm_phase_sub_circleGridCenter_lt H (ZMod.toAddCircle (r * x))

/-- One grid works at the prescribed precision for every modulus and frequency. -/
theorem exists_grid_character_approximation {η : ℝ} (hη : 0 < η) :
    ∃ H : ℕ, ∃ _ : NeZero H, ∀ (n : ℕ) [NeZero n] (r x : ZMod n),
      ‖ZMod.stdAddChar (-(x * r)) - conj (circleGridCenter H (circleGridLabel H (ZMod.toAddCircle (r * x))))‖ ≤ η / 4 := by
  obtain ⟨H,hH⟩ := exists_nat_gt ((2 * Real.pi) / (η / 4))
  have hH' : (0 : ℝ) < H := (by positivity : 0 < (2 * Real.pi) / (η / 4)).trans hH
  let _ : NeZero H := ⟨(Nat.cast_pos.mp hH').ne'⟩
  refine ⟨H, inferInstance, fun n _ r x => (norm_character_sub_circleGridCenter_lt H r x).le.trans ?_⟩
  exact (div_le_iff₀ hH').mpr (by simpa [mul_comm] using (div_lt_iff₀ (by positivity : 0 < η / 4)).mp hH |>.le)

end Erdos361
