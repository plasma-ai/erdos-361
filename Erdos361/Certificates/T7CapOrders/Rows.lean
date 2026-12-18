module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.ZMod.Basic

/-!
# The rows of a branch of the small-order pair cap at 23/60

The label masses `μ` of a saturated pair at an index `e` with target label `b`, half-word `C`
and positive nonzero labels `Π` satisfy the packing, tail, zero-class and receiver rows
at `s = 23/60`, least scale `a₀ = 1/24` and tail height `C₀ = 11/24`, for words of length at
most `8` over `Π`. At `e = 11, 13` the zero-label ceilings `C₁₁ = 7/30` and `C₁₃ = 2/15` add the
dense-zero row `μ_0 ≤ max(s - C_e/2, s/2 - a₀/4)`.
-/

@[expose] public section

namespace Erdos361.Certificates.T7CapOrders

/-- The rows of the branch `(C, Π)` at the index `e` and target `b` for the masses `μ`. -/
structure BranchRows (e : ℕ) (b : ZMod e) (C Q : Finset (ZMod e)) (μ : ZMod e → ℚ) : Prop where
  /-- (P) packing. -/
  pack : ∀ r ∈ insert 0 Q, μ r ≤ 23 / 60 - 1 / 24
  /-- The dense-zero row at `e = 11`. -/
  dense11 : e = 11 → μ 0 ≤ 4 / 15
  /-- The dense-zero row at `e = 13`. -/
  dense13 : e = 13 → μ 0 ≤ 19 / 60
  /-- (ii) tail rows. -/
  tail : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
    b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * (23 / 60) - 1 + 11 / 24
  /-- (iii) zero-class rows. -/
  zero : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) → ∑ i, w i = b →
    μ 0 + ∑ i, μ (w i) ≤ 23 / 60 + max 0 ((k : ℚ) * (23 / 60) - 1) + max 0 (11 / 24 - 23 / 60)
  /-- (iv) receiver rows. -/
  receiver : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) → ∑ i, w i = b →
    (∃ i, w i ∈ C) → ∑ i, μ (w i) ≤ k * (23 / 60) - 1 + max 0 (11 / 24 - 23 / 60) +
      max 0 (1 - ((k : ℚ) - 1) * (23 / 60) - 1 / 24)

end Erdos361.Certificates.T7CapOrders
