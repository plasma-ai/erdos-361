module

public import Erdos361.Certificates.Kernel
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine endpoint comparisons for Row 15 -/

@[expose] public section

namespace Erdos361.Certificates.Row15Cells

/-- An affine expression with the positive and negative parts of both coefficients. -/
structure Affine where
  /-- The positive slope. -/
  slopePos : NQ
  /-- The negative slope. -/
  slopeNeg : NQ
  /-- The positive constant. -/
  constPos : NQ
  /-- The negative constant. -/
  constNeg : NQ

namespace Affine

/-- Interpret the difference of coefficients over the reals. -/
noncomputable def val (f : Affine) (a : ℝ) : ℝ :=
  ((f.slopePos.val : ℝ) - f.slopeNeg.val) * a + ((f.constPos.val : ℝ) - f.constNeg.val)

/-- A constant nonnegative rational expression. -/
def constant (x : NQ) : Affine := ⟨⟨0, 0⟩, ⟨0, 0⟩, x, ⟨0, 0⟩⟩

/-- The variable minimum scale. -/
def arg : Affine := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- Add affine expressions. -/
def add (f g : Affine) : Affine :=
  ⟨f.slopePos.add g.slopePos, f.slopeNeg.add g.slopeNeg, f.constPos.add g.constPos,
    f.constNeg.add g.constNeg⟩

/-- Subtract affine expressions. -/
def sub (f g : Affine) : Affine :=
  ⟨f.slopePos.add g.slopeNeg, f.slopeNeg.add g.slopePos, f.constPos.add g.constNeg,
    f.constNeg.add g.constPos⟩

/-- Multiply an expression by a nonnegative rational. -/
def mul (f : Affine) (q : NQ) : Affine :=
  ⟨f.slopePos.mul q, f.slopeNeg.mul q, f.constPos.mul q, f.constNeg.mul q⟩

/-- Multiply an expression by a natural. -/
def nsmul (f : Affine) (h : ℕ) : Affine :=
  ⟨f.slopePos.nsmul h, f.slopeNeg.nsmul h, f.constPos.nsmul h, f.constNeg.nsmul h⟩

/-- Divide an expression by a natural. -/
def divNat (f : Affine) (h : ℕ) : Affine :=
  ⟨f.slopePos.divNat h, f.slopeNeg.divNat h, f.constPos.divNat h, f.constNeg.divNat h⟩

private theorem zero_val : (NQ.val ⟨0, 0⟩ : ℝ) = 0 := by norm_num [NQ.val, NQ.den]

/-- The constant expression evaluates to its specified value. -/
@[simp] theorem val_constant (x : NQ) (a : ℝ) : (constant x).val a = x.val := by
  simp [val, constant, zero_val]

/-- The variable expression evaluates to its input. -/
@[simp] theorem val_arg (a : ℝ) : arg.val a = a := by
  have hone : (NQ.val ⟨1, 0⟩ : ℝ) = 1 := by norm_num [NQ.val, NQ.den]
  simp [val, arg, zero_val, hone]

/-- Evaluation respects addition. -/
@[simp] theorem val_add (f g : Affine) (a : ℝ) : (f.add g).val a = f.val a + g.val a := by
  simp only [val, add, NQ.val_add, Rat.cast_add]
  ring

/-- Evaluation respects subtraction. -/
@[simp] theorem val_sub (f g : Affine) (a : ℝ) : (f.sub g).val a = f.val a - g.val a := by
  simp only [val, sub, NQ.val_add, Rat.cast_add]
  ring

/-- Evaluation respects multiplication by a rational. -/
@[simp] theorem val_mul (f : Affine) (q : NQ) (a : ℝ) : (f.mul q).val a = f.val a * q.val := by
  simp only [val, mul, NQ.val_mul, Rat.cast_mul]
  ring

/-- Evaluation respects multiplication by a natural. -/
@[simp] theorem val_nsmul (f : Affine) (h : ℕ) (a : ℝ) : (f.nsmul h).val a = h * f.val a := by
  simp only [val, nsmul, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast]
  ring

/-- Evaluation respects division by a natural. -/
@[simp] theorem val_divNat (f : Affine) (h : ℕ) (a : ℝ) : (f.divNat h).val a = f.val a / h := by
  simp only [val, divNat, NQ.val_divNat, Rat.cast_div, Rat.cast_natCast]
  simp only [div_eq_mul_inv]
  ring

/-- Evaluate the positive part of an expression at the rational endpoint. -/
def positivePart (f : Affine) (x : NQ) : NQ := (f.slopePos.mul x).add f.constPos

/-- Evaluate the negative part of an expression at the rational endpoint. -/
def negativePart (f : Affine) (x : NQ) : NQ := (f.slopeNeg.mul x).add f.constNeg

/-- Check weak nonnegativity on both endpoints. -/
def checkLE (f : Affine) (lo hi : NQ) : Bool :=
  NQ.le (f.negativePart lo) (f.positivePart lo) &&
    NQ.le (f.negativePart hi) (f.positivePart hi)

/-- Check strict positivity on both endpoints. -/
def checkLT (f : Affine) (lo hi : NQ) : Bool :=
  NQ.lt (f.negativePart lo) (f.positivePart lo) &&
    NQ.lt (f.negativePart hi) (f.positivePart hi)

private theorem lower_at_endpoint (f : Affine) {lo a hi : ℝ} (hl : lo ≤ a) (hh : a ≤ hi) :
    f.val lo ≤ f.val a ∨ f.val hi ≤ f.val a := by
  let slope : ℝ := (f.slopePos.val : ℝ) - f.slopeNeg.val
  by_cases h : 0 ≤ slope
  · left
    have hdiff : f.val a - f.val lo = slope * (a - lo) := by dsimp [val, slope]; ring
    linarith only [hdiff, mul_nonneg h (sub_nonneg.mpr hl)]
  · right
    have hdiff : f.val a - f.val hi = slope * (a - hi) := by dsimp [val, slope]; ring
    linarith only [hdiff, mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (sub_nonpos.mpr hh)]

private theorem val_eq_parts (f : Affine) (x : NQ) :
    f.val x.val = (f.positivePart x).val - (f.negativePart x).val := by
  simp only [val, positivePart, negativePart, NQ.val_add, NQ.val_mul, Rat.cast_add, Rat.cast_mul]
  ring

/-- An affine expression that is nonnegative at both endpoints is nonnegative in the cell. -/
theorem checkLE_sound {f : Affine} {lo hi : NQ} (h : f.checkLE lo hi = true)
    {a : ℝ} (hl : (lo.val : ℝ) ≤ a) (hh : a ≤ (hi.val : ℝ)) : 0 ≤ f.val a := by
  obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
  have hle (x : NQ) (hx : NQ.le (f.negativePart x) (f.positivePart x) = true) :
      0 ≤ f.val x.val := by
    rw [val_eq_parts]
    exact sub_nonneg.mpr (Rat.cast_le.mpr ((NQ.le_iff _ _).mp hx))
  rcases lower_at_endpoint f hl hh with H | H
  · exact (hle lo hlo).trans H
  · exact (hle hi hhi).trans H

/-- An affine expression that is strictly positive at both endpoints is positive in the cell. -/
theorem checkLT_sound {f : Affine} {lo hi : NQ} (h : f.checkLT lo hi = true)
    {a : ℝ} (hl : (lo.val : ℝ) ≤ a) (hh : a ≤ (hi.val : ℝ)) : 0 < f.val a := by
  obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
  have hlt (x : NQ) (hx : NQ.lt (f.negativePart x) (f.positivePart x) = true) :
      0 < f.val x.val := by
    rw [val_eq_parts]
    exact sub_pos.mpr (Rat.cast_lt.mpr ((NQ.lt_iff _ _).mp hx))
  rcases lower_at_endpoint f hl hh with H | H
  · exact (hlt lo hlo).trans_le H
  · exact (hlt hi hhi).trans_le H

end Affine

end Erdos361.Certificates.Row15Cells
