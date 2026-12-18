module

public import Erdos361.UpperBound.Shared.Statements

/-! # Four sufficient tests for a short prefix on the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Each alternative forces the prefix through `y` to have mass less than `z`. -/
def SevenEarlyTests (s a y z : ℝ) : Prop :=
  (0 < z ∧ y - a < z) ∨
  (y ≤ 1 / 6 ∧ y < 7 * z) ∨
  (0 < z ∧ y - a < 2 * z ∧ 14 * a + 2 * y - 2 * z < 1 ∧ 1 < 16 * (a + z)) ∨
  (y ≤ 25 * z ∧ 0 < z ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ 25 → h * y - h * (h + 1 : ℝ) * z / 2 < 1 / 2) ∧
    (y - a < 7 * z ∨
      (y - a < 9 * z ∧ 2 * (y - 7 * z) < 1 - 3 * s ∧ 3 * y < 28 * z)))

end Erdos361.Reciprocal
