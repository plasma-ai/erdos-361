module

public import Erdos361.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Erdos361

/-- Every avoiding set in the interval has at most as many elements as the interval. -/
theorem maximumSize_le (c : ℚ) (n : ℕ) : maximumSize c n ≤ ⌊c * n⌋₊ := by
  classical
  unfold maximumSize
  apply Finset.sup_le
  intro A hA
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hcard := Finset.card_le_card hsub
  simpa [Nat.card_Icc] using hcard

end Erdos361
