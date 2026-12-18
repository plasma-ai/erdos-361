module

public import Erdos361.Certificates.T6HighShell.Eliminate
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # The rational donor check on the highest scale strip -/

@[expose] public section

namespace Erdos361.Certificates.T6HighShell

/-- The least compatible arity at or above twice the Lev parameter. -/
def firstArity (d k : ℕ) : ℕ := d * ((2 * k + d - 1) / d)

/-- The variables are the donor maximum, the minimum scale and the donor mass. -/
def trimBase (d k : ℕ) : List (Bound 3) :=
  [⟨![0, 1, 0], 151 / 2310⟩, ⟨![0, -1, 0], -(1223 / 20020)⟩,
    ⟨![1, 3 / 2, 0], 1 / 2 - 921 / 3080⟩,
    ⟨![-1, 1, (d : ℚ) * k], 0⟩, ⟨![1, -1, -(d * ((k : ℚ) + 1))], 0⟩,
    ⟨![0, 3 / 44, -1], 921 / 3080 - 1 / 4 - 3 / 56⟩]

/-- The donor's lower endpoint at arity `h` is at or above the target. -/
def leftRow (d k h : ℕ) : Bound 3 :=
  ⟨![-2 * (k : ℚ), 2 * (k : ℚ) - h, (k : ℚ) * (k + 1) * d], -1⟩

/-- The donor's upper endpoint at arity `h` is at or below the target. -/
def rightRow (d k h : ℕ) : Bound 3 :=
  ⟨![(h : ℚ) - 2 * k, 2 * (k : ℚ), (k : ℚ) * (k + 1) * d], 1⟩

/-- A representative first seam in the dense unit-step donor branch. -/
theorem trim_sample :
    infeasible (rightRow 1 1 10 :: leftRow 1 1 11 :: trimBase 1 1) = true := by decide +kernel

/-- The first-arity inequality requires only the orders and parameters
that can occur in this strip. -/
theorem firstArity_ge {d k : ℕ} (hd : 0 < d) (hd' : d ≤ 5) (hk' : k ≤ 5) :
    2 * k ≤ firstArity d k := by
  have h : ∀ (d k : Fin 6), 0 < d.val → 2 * k.val ≤ firstArity d.val k.val := by decide +kernel
  exact h ⟨d, by omega⟩ ⟨k, by omega⟩ hd

end Erdos361.Certificates.T6HighShell
