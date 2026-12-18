module

public import Erdos361.Certificates.Row17Saturated.Checker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-! # Normalized supports for the two small saturated quotients -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row17Saturated

variable {k : ℕ}


/-- The support of tails, expressed in the normalized quotient. -/
def supportSet (ctx : Context k) : Finset (ZMod ctx.order) :=
  (ctx.support.map (fun c : ℕ => (c : ZMod ctx.order))).toFinset

/-- The label list contains exactly the eligible nonzero classes, with a pure hit at each arity. -/
def ContextFacts (ctx : Context k) : Prop :=
  (∀ i, (ctx.label i : ZMod ctx.order) ≠ 0) ∧
  (∀ i j, (ctx.label i : ZMod ctx.order) = ctx.label j → i = j) ∧
  (∀ r : ZMod ctx.order, r ≠ 0 → (∀ c ∈ supportSet ctx, c + r ≠ ctx.target) →
    ∃ i, (ctx.label i : ZMod ctx.order) = r) ∧
  (∀ i, 2 ≤ ctx.arity i ∧ ctx.arity i • (ctx.label i : ZMod ctx.order) = ctx.target)

instance (ctx : Context k) [NeZero ctx.order] : Decidable (ContextFacts ctx) := by
  unfold ContextFacts
  infer_instance

/-- The four order-seven half-supports at normalized target six. -/
theorem support_cover_seven : ∀ C : Finset (ZMod 7),
    0 ∈ C → C.card = 3 → (6 : ZMod 7) ∉ C + C →
    C = {0, 1, 2} ∨ C = {0, 1, 4} ∨ C = {0, 2, 5} ∨ C = {0, 4, 5} := by
  decide +kernel

/-- The eight order-nine half-supports at normalized target three. -/
theorem support_cover_nine : ∀ C : Finset (ZMod 9),
    0 ∈ C → C.card = 4 → (3 : ZMod 9) ∉ C + C →
    C = {0, 1, 4, 5} ∨ C = {0, 1, 4, 7} ∨ C = {0, 1, 5, 8} ∨ C = {0, 1, 7, 8} ∨
    C = {0, 2, 4, 5} ∨ C = {0, 2, 4, 7} ∨ C = {0, 2, 5, 8} ∨ C = {0, 2, 7, 8} := by
  decide +kernel

end Erdos361.Certificates.Row17Saturated
