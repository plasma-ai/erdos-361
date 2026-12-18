module

public import Erdos361.UpperBound.Rows.Row24.UpperPackingModes

/-! # The three deficits and four upper arms for the strict packing comparison -/

@[expose] public section

namespace Erdos361.Reciprocal

def FinalDeficit (s a p d : ℝ) : Prop :=
  d = 0 ∨ d = (2 * (s - 4 * a) - 9 * p) / 9 ∨ d = (4 * (s - 4 * a) - 11 * p) / 33

def FinalArm (s a p f : ℝ) : Prop :=
  let W := s - 4 * a
  let g := (5 * s - 1) / 11 - (24 * s - 7) / 33
  f = a ∨ (f = 12 * a / 11 + p ∧ p ≤ 2 * (W - g) / 11) ∨
    (f = 16 * a / 16 + p ∧ p ≤ 3 * (W - g) / 16) ∨
    (f = 16 * a / 17 + p ∧ p ≤ 4 * (W - g) / 17)

end Erdos361.Reciprocal
