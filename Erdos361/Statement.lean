module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statement of Erdős Problem 361: the leading term for forbidden subset sums

The definitions here repeat those of `Challenge.lean` for the proof
development; Comparator requires them to agree exactly.
-/

@[expose] public section

namespace Erdos361

/-- No subset of A has sum n. -/
def Avoids (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ B ∈ A.powerset, ∑ b ∈ B, b ≠ n

/-- Maximum cardinality of a subset of [1, floor(c n)] avoiding sum n. -/
noncomputable def maximumSize (c : ℚ) (n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 ⌊c * n⌋₊).powerset).filter (fun A => Avoids A n)).sup Finset.card

/-- Maximum cardinality for a real endpoint parameter. -/
noncomputable def maximumSizeReal (c : ℝ) (n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 ⌊c * n⌋₊).powerset).filter (fun A => Avoids A n)).sup Finset.card

/-- Every positive natural number has a non-divisor that is at least `2`. At `n = 0` the
statement holds with `d = 2`. -/
theorem exists_nondivisor (n : ℕ) : ∃ d : ℕ, 2 ≤ d ∧ (n = 0 ∨ ¬ d ∣ n) :=
  (Nat.eq_zero_or_pos n).elim (fun h => ⟨2, Nat.le_refl 2, Or.inl h⟩) fun h =>
    ⟨n + 1, Nat.succ_le_succ h, Or.inr (Nat.not_dvd_of_pos_of_lt h (Nat.lt_succ_self n))⟩

/-- The least positive non-divisor of a positive `n`, with value `2` at `n = 0`. -/
noncomputable def leastNondivisor (n : ℕ) : ℕ :=
  Nat.find (exists_nondivisor n)

/-- Maximum cardinality for positive integers strictly below `n / k` when `k > 0`. -/
noncomputable def strictMaximumSize (k n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 ((n - 1) / k)).powerset).filter (fun A => Avoids A n)).sup Finset.card

/-- The leading coefficient at the reciprocal `1 / k`. -/
noncomputable def reciprocalCoefficient (k n : ℕ) : ℚ :=
  1 / ((k : ℚ) * (min (leastNondivisor n) (k + 1) : ℕ))

end Erdos361
