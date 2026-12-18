module

public import Erdos361.Reciprocal.Lower
import Mathlib.Tactic.Linarith

/-! # The multiples construction for arbitrary real cutoffs -/

@[expose] public section

namespace Erdos361

/-- Using every positive multiple of a nondivisor gives an exact integer
lower bound at every real cutoff. -/
theorem multiples_floor_lower {d n : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ n) (s : ℝ) :
    ⌊s * n / d⌋₊ ≤ maximumSizeReal s n := by
  rw [Nat.floor_div_natCast, ← Reciprocal.multiplesInInterval_card _ hd]
  exact Reciprocal.le_intervalMaximumSize (Reciprocal.multiplesInInterval_subset _ hd)
    (Reciprocal.multiplesInInterval_avoids _ hnd)

/-- Rounding the multiples count loses at most one site, uniformly in n. -/
theorem multiples_lower {d n : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ n) (s : ℝ) :
    n * (s / d) - 1 ≤ (maximumSizeReal s n : ℝ) := by
  have h : (⌊s * n / d⌋₊ : ℝ) ≤ maximumSizeReal s n :=
    Nat.cast_le.mpr (multiples_floor_lower hd hnd s)
  rw [mul_div_assoc', mul_comm (n : ℝ) s]
  linarith [Nat.lt_floor_add_one (s * n / d)]

end Erdos361
