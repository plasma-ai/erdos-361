module

public import Erdos361.UpperBound.Rows.Row16.G15RetainedConductor

/-! # Physical parameters certified by a late upper interleaved region -/

@[expose] public section

namespace Erdos361.Row16

/-- The order-seven ramp on the late upper strip. -/
noncomputable def lateRamp (s : ℝ) : ℝ := (2 * s - 1 / 6) / 7

/-- The cutoff retained after interleaving the top windows. -/
noncomputable def lateRetained (s a : ℝ) (p q : ℕ) : ℝ := s - ((p + q : ℕ) : ℝ) * a

/-- The allowance left from the ramp after charging the top windows. -/
noncomputable def lateAllowance (s a : ℝ) (p q : ℕ) : ℝ := lateRamp s - ((p + q : ℕ) : ℝ) * a / 4

/-- The normalized residue controlling the two period budgets. -/
noncomputable def lateResidue (s a : ℝ) (p q : ℕ) : ℝ := 4 * s - 1 - ((p + q : ℕ) : ℝ) * a

/-- One closed upper interleaved region supplies two periods, their budgets,
and one of three ways to bound the retained prefix. -/
structure UpperInterleavedWitness (s a : ℝ) where
  /-- The number of least elements in the shorter period. -/
  p : ℕ
  /-- The number of least elements in the longer period. -/
  q : ℕ
  /-- The extra height in units of the true minimum. -/
  extra : ℝ
  p_pos : 0 < p
  p_le_q : p ≤ q
  mode : extra = 0 ∨ (extra = 4 / 5 ∧ 3 / 100 ≤ a)
  retained_nonneg : 0 ≤ lateRetained s a p q
  doubled_budget : lateResidue s a p q ≤ (p : ℝ) * a
  tail_budget : lateResidue s a p q ≤ (p : ℝ) * a / 2 + extra * a
  finish :
    let A := lateRetained s a p q
    let T := lateAllowance s a p q
    (0 ≤ T ∧ A - a ≤ T) ∨
      (A ≤ 1 / 5 ∧ A ≤ 16 * T ∧ g15PrefixCap A ≤ T) ∨
      (p + q = 4 ∧ 0 ≤ T ∧ s - 2 * lateRamp s ≤ 3 * a ∧
        8 * a ≤ 1 - 2 * s + 2 * lateRamp s ∧ 1 ≤ 16 * lateRamp s)

end Erdos361.Row16
