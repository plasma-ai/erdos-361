module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Erdos361

open scoped ComplexConjugate

/-- The unit complex phase of a real coordinate measured in turns. -/
noncomputable def phaseWave (t : ℝ) : ℂ := Circle.exp (2 * Real.pi * t)

@[simp] theorem norm_phaseWave (t : ℝ) : ‖phaseWave t‖ = 1 := Circle.norm_coe _

theorem phaseWave_add (t u : ℝ) : phaseWave (t + u) = phaseWave t * phaseWave u := by
  simp only [phaseWave, mul_add, Circle.exp_add, Circle.coe_mul]

theorem phaseWave_neg (t : ℝ) : phaseWave (-t) = conj (phaseWave t) := by
  simp only [phaseWave, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- Chord length is bounded by arc length on the unit circle. -/
theorem norm_phaseWave_sub_le (t u : ℝ) : ‖phaseWave t - phaseWave u‖ ≤ 2 * Real.pi * |t - u| := by
  have hti : phaseWave (t - u) = Complex.exp (Complex.I * ((2 * Real.pi * (t - u) : ℝ) : ℂ)) := by
    rw [phaseWave, Circle.coe_exp, mul_comm]
  calc
    _ = ‖(phaseWave (t - u) - 1) * phaseWave u‖ := by
      rw [sub_mul, one_mul, ← phaseWave_add, sub_add_cancel]
    _ = ‖phaseWave (t - u) - 1‖ := by rw [norm_mul, norm_phaseWave, mul_one]
    _ ≤ ‖2 * Real.pi * (t - u)‖ := by rw [hti]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |t - u| := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

end Erdos361
