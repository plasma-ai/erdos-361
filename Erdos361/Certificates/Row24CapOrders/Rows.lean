module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The rows of a branch of the small-order pair cap of row 24

The label masses `μ` of a saturated pair at an index `e` with target label `b`, half-word `C`
and positive nonzero labels `Π` satisfy the following rows at cutoff `s`, least scale `a₀`
and tail ceiling `c` for words of length at most `8` over `Π`. At `e = 11, 13` the conductor
ceilings `C₁₁ = 1 - 2s` and `C₁₃ = (3 - 4s)/11` add the dense-zero row
`μ_0 ≤ max(s - C_e/2, s/2 - a₀/4)`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

/-- The rows of the branch `(C, Π)` at the index `e`, target `b`, cutoff `s`, tail ceiling `c`
and least scale `a₀` for the masses `μ`. -/
structure BranchRows (e : ℕ) (b : ZMod e) (C Q : Finset (ZMod e)) (s c a₀ : ℝ)
    (μ : ZMod e → ℝ) : Prop where
  /-- (P) packing. -/
  pack : ∀ r ∈ insert 0 Q, μ r ≤ s - a₀
  /-- The dense-zero row at `e = 11`. -/
  dense11 : e = 11 → μ 0 ≤ max (s - (1 - 2 * s) / 2) (s / 2 - a₀ / 4)
  /-- The dense-zero row at `e = 13`. -/
  dense13 : e = 13 → μ 0 ≤ max (s - (3 - 4 * s) / 11 / 2) (s / 2 - a₀ / 4)
  /-- (ii) tail rows. -/
  tail : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
    b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + c
  /-- (iii) zero-class rows. -/
  zero : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) → ∑ i, w i = b →
    μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) + max 0 (c - s)
  /-- (iv) receiver rows. -/
  receiver : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) → ∑ i, w i = b →
    (∃ i, w i ∈ C) → ∑ i, μ (w i) ≤ k * s - 1 + max 0 (c - s) + max 0 (1 - (k - 1) * s - a₀)

end Erdos361.Certificates.Row24CapOrders
