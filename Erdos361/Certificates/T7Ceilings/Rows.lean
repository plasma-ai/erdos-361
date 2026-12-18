module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The rows of the zero-label ceilings at 23/60

The label masses `μ` of a profile at an index `e` with target label `b`, whose label `0` has a
tail from height `c`, satisfy the rows of `CeilingRows` with
`C = {0}` and tail height `c`, at `s = 23/60`: the target label is empty, every mass is
at most the packing bound, and the tail and zero-class rows hold for words of nonzero labels
of positive mass that sum to `b`. The default packing bound is `s - 1/24`.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Ceilings

/-- The rows of the masses `μ` at the index `e`, target `b` and zero-label ceiling `c`. -/
structure CeilingRows (e : ℕ) (b : ZMod e) (c : ℝ) (μ : ZMod e → ℝ)
    (packing : ℝ := 41 / 120) : Prop where
  /-- The target label is empty. -/
  empty : μ b = 0
  /-- (P) packing. -/
  pack : ∀ r, μ r ≤ packing
  /-- (ii) tail rows. -/
  tail : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
    ∑ i, w i = b → ∑ i, μ (w i) ≤ k * (23 / 60) - 1 + c
  /-- (iii) zero-class rows. -/
  zero : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
    ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ 23 / 60 + max 0 ((k : ℝ) * (23 / 60) - 1)

end Erdos361.Certificates.T7Ceilings
