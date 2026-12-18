module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Insert
public import Mathlib.Basic.Real.Basic

/-! # Order-nine receiver rows -/

@[expose] public section

namespace Erdos361.Certificates.Cert6B

/-- The mass cap on one label or the deficit inequality for a target word. -/
inductive Row where
  | cap (label : ℕ)
  | word (labels : List ℕ)

/-- The slots in the row's sum, including the zero receiver for a word. -/
def Row.slots : Row → List ℕ
  | .cap label => [label]
  | .word labels => 0 :: labels

/-- The right side in units of one seventy-eighth. -/
def Row.rhs : Row → ℕ
  | .cap label => if label = 0 then 26 else 33
  | .word labels => 26 + (33 * labels.length - 78)

/-- The mass bounds and the deficit rows for words of positive nonzero labels. -/
def ReceiverRows (Q : Finset ℕ) (m : ℕ → ℝ) : Prop :=
  (∀ r, 0 ≤ m r) ∧ m 0 ≤ 1 / 3 ∧ (∀ r ∈ Q, m r ≤ 11 / 26) ∧
  ∀ w : List ℕ, 2 ≤ w.length → w.length ≤ 7 → w.sum % 9 = 3 →
    (∀ r ∈ w, r ∈ Q) → m 0 + (w.map m).sum ≤ 1 / 3 + max 0 ((w.length : ℝ) * (11 / 26) - 1)

end Erdos361.Certificates.Cert6B
