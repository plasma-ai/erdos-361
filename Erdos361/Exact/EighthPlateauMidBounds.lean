module

public import Mathlib.Basic.Real.Basic

/-! # Reflected donor bounds for the plateau at three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The two sixfold and two fivefold bounds for a step-one donor. -/
def EighthDonorBounds (a s b p u v : ℝ) (j : ℕ) : Prop :=
  let D := j * (b - a) - ((j * (j + 1) / 2 : ℕ) : ℝ) * p
  let R := max 0 (s - 1 + 5 * a)
  let y := (1 + a) / 2 - 2 * b
  v + p ≤ D + R + max 0 (1 - 6 * b - (s - 2 * a)) + p ∧
  v + p ≤ D + R + max 0 (1 - 6 * b - (1 + a) / 2 + s) + a / 2 - u ∧
  1 / 12 ≤ a / 2 - 3 * p + max 0 (1 - 5 * b - 2 * a) + max 0 (1 - 5 * b - y) + R + D ∧
  1 / 12 ≤ a / 2 - 2 * p + max 0 (1 - 5 * b - s + a) + max 0 (1 - 5 * b - y) + R + D

end Erdos361.Reciprocal
