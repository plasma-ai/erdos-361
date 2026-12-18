module

public import Erdos361.Certificates.Cert6B.Rows
public import Mathlib.Data.Finset.Powerset

/-! # Exact checker for the order-nine duals -/

@[expose] public section

namespace Erdos361.Certificates.Cert6B

/-- A receiver row and its nonnegative multiplier in units of one twelfth. -/
abbrev WeightedRow := Row × ℕ

/-- Check the named cap or the length, target and support of a word. -/
def rowOK (Q : Finset ℕ) : Row → Bool
  | .cap label => decide (label ∈ insert 0 Q)
  | .word labels => Nat.ble 2 labels.length && Nat.ble labels.length 7 &&
      Nat.beq (labels.sum % 9) 3 && labels.all (fun r => decide (r ∈ Q))

/-- The combined coefficient of a label. -/
def load (rows : List WeightedRow) (r : ℕ) : ℕ :=
  (rows.map fun (row, w) => w * row.slots.count r).sum

/-- Check row validity, objective coverage, and the bound `94/117 = 752/(12*78)`. -/
def dualOK (Q : Finset ℕ) (rows : List WeightedRow) : Bool :=
  rows.all (fun (r, _) => rowOK Q r) &&
  decide (∀ r ∈ insert 0 Q, 12 ≤ load rows r) &&
  Nat.ble ((rows.map fun (r, w) => w * r.rhs).sum) 752

/-- The labels that can be positive in at least one saturated support at target three. -/
def eligibleLabels : Finset ℕ := {1, 2, 4, 5, 6, 7, 8}

/-- At most one element from each complementary pair can be positive. -/
def AvoidsPairs (Q : Finset ℕ) : Prop :=
  ¬ (1 ∈ Q ∧ 2 ∈ Q) ∧ ¬ (4 ∈ Q ∧ 8 ∈ Q) ∧ ¬ (5 ∈ Q ∧ 7 ∈ Q)

instance (Q : Finset ℕ) : Decidable (AvoidsPairs Q) := by
  unfold AvoidsPairs
  infer_instance

/-- Exactly the distinct nonzero mass supports from the eight saturated half supports. -/
def supports : Finset (Finset ℕ) := eligibleLabels.powerset.filter AvoidsPairs

end Erdos361.Certificates.Cert6B
