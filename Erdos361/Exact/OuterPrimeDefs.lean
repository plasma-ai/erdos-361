module

public import Erdos361.Exact.CriticalMultiples
public import Erdos361.Exact.OuterPairs
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counts on a prime ramp with one active nonzero class -/

@[expose] public section

namespace Erdos361.Reciprocal

def outerPrimeCount (p N n : ℕ) : ℕ :=
  N / p + ((N + n) / p - n / (p - 1))

def outerPrimeAdjust (p n : ℕ) : ℕ :=
  (2 * n / (p - 1)) % 2

def outerPrimeLow (p N n : ℕ) : ℕ :=
  outerPrimeCount p N n + p / 2 - outerPrimeAdjust p n

def outerPrimeHigh (p N n : ℕ) : ℕ :=
  n / 2 - N + outerPrimeCount p N n + 1 - outerPrimeAdjust p n

namespace OuterPrime

/-- Write the threshold as m + a/2. A term x of label one has
x + n = p * j, with the strict sites starting at j = m + 1. -/
structure Data (p n N t m a : ℕ) : Prop where
  prime : p.Prime
  large : 5 ≤ t
  odd : p = 2 * t + 1
  nd : ¬ p ∣ n
  even : 2 ∣ n
  bit : a ≤ 1
  target : n = t * (2 * m + a)
  size : p * (t + 1) < m
  room : m + p * p ≤ N
  top : N < 2 * m

variable {p n N t m a : ℕ} (D : Data p n N t m a)

include D

theorem Data.shift : m + n = p * m + t * a := by
  rw [D.target, D.odd]
  ring

theorem Data.half : 2 * N + 1 ≤ n := by
  have := Nat.mul_le_mul_right (2 * m + a) D.large
  have := D.target
  have := D.top
  omega

theorem Data.endpoints : m + p ≤ (N + n) / p := by
  apply (Nat.le_div_iff_mul_le D.prime.pos).mpr
  nlinarith only [D.shift, D.room, Nat.zero_le (t * a)]

theorem Data.round : n / (p - 1) = m ∧ outerPrimeAdjust p n = a := by
  have ht := D.large
  have h := D.odd
  have ha := D.bit
  have hr : p - 1 = 2 * t := by omega
  have he : 2 * n = (2 * m + a) * (2 * t) := by rw [D.target]; ring
  unfold outerPrimeAdjust
  rw [hr, he, Nat.mul_div_cancel _ (by omega : 0 < 2 * t)]
  refine ⟨le_antisymm ?_ ?_, by omega⟩
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * t)]
    nlinarith [D.target]
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)]
    nlinarith [D.target]

end OuterPrime

end Erdos361.Reciprocal
