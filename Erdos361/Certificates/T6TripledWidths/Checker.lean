module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-! # Integer certificates for the tripled width repairs

All bounds in a core use one common denominator. A repair uses either its individual
caps alone, an incompatible negative cap, or a single word row with the missing load
covered by individual caps.
-/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The fixed order, target and scaled width data for one tripled core. -/
structure Core where
  /-- The modulus of the actual quotient. -/
  order : ℕ
  /-- The omitted target residue. -/
  target : ℕ
  /-- Its aperiodic core support. -/
  support : List ℕ
  /-- The common positive denominator of the cap and tail numerators. -/
  denominator : ℕ
  /-- The cutoff `921/3080`, in units of the common denominator. -/
  cutoff : ℕ
  /-- The first tail height, in units of the common denominator. -/
  firstHeight : ℕ
  /-- The least available tail height at each label, in the same units. -/
  tails : List (Option ℕ)
  /-- The scaled upper bound on the width at each eligible label, including zero. -/
  caps : List ℤ

/-- A row bounds one word, with a possible extra coefficient two on the zero receiver. -/
structure WordRow where
  /-- The list of nonzero labels in the word, with their multiplicities. -/
  word : List ℕ
  /-- Whether this is the zero-receiver inequality for a word hitting the target. -/
  receiver : Bool

/-- The arithmetic evidence for a candidate support. -/
inductive Witness
  | impossible (label : ℕ)
  | direct
  | dual (row : WordRow) (divisor : ℕ)

/-- A candidate support and the witness bounding its total width. -/
structure Case where
  /-- The nonzero labels that are present. -/
  labels : List ℕ
  /-- The arithmetic witness. -/
  witness : Witness

/-- The width coordinates of a case, with the zero receiver included. -/
def Case.columns (c : Case) : List ℕ := 0 :: c.labels

/-- The signed numerator of an individual cap. -/
def Core.cap (c : Core) (i : ℕ) : ℤ := c.caps[i]?.getD 0

/-- The scaled benchmark numerator `3 * order * denominator`. -/
def Core.benchmark (c : Core) : ℤ := 3 * (c.order : ℤ) * c.denominator

/-- The coefficient of a width in a word row. -/
def WordRow.coeff (r : WordRow) (i : ℕ) : ℕ :=
  r.word.count i + if r.receiver && i == 0 then 2 else 0

/-- The residue that completes the word to the omitted target. -/
def WordRow.complement (r : WordRow) (c : Core) : ℕ :=
  (c.target + c.order - r.word.sum % c.order) % c.order

/-- The word bound is available if there is a complementary tail or the word hits the target. -/
def WordRow.valid (r : WordRow) (c : Core) (a : Case) : Bool :=
  Nat.blt 0 r.word.length && Nat.ble r.word.length 8 && r.word.all a.labels.contains &&
    (if r.receiver then r.word.sum % c.order == c.target
      else (c.tails[r.complement c]?.getD none).isSome)

/-- The scaled right-hand side of the word row. -/
def WordRow.bound (r : WordRow) (c : Core) : ℤ :=
  (r.word.length : ℤ) * c.cutoff - c.denominator +
    if r.receiver then 2 * (c.firstHeight : ℤ)
    else (c.tails[r.complement c]?.getD none).getD 0

/-- The remainder after using the word row with multiplier `1 / divisor`. Before dividing,
each coordinate needs `divisor - coefficient` more load, truncated at zero. -/
def residual (c : Core) (a : Case) (r : WordRow) (divisor : ℕ) : ℤ :=
  (a.columns.map fun i => ((divisor - r.coeff i : ℕ) : ℤ) * c.cap i).sum

/-- Verify the columns and the integer inequality for the selected certificate. -/
def caseOK (c : Core) (a : Case) : Bool :=
  Nat.blt 0 c.order && Nat.blt 0 c.denominator &&
  a.labels.all (fun i => Nat.blt 0 i && Nat.blt i c.order) &&
  (match a.witness with
  | .impossible i => a.columns.contains i && decide (c.cap i < 0)
  | .direct => decide (56 * (a.columns.map c.cap).sum < c.benchmark)
  | .dual row divisor => row.valid c a && Nat.blt 0 divisor &&
      decide (56 * (row.bound c + residual c a row divisor) < c.benchmark * (divisor : ℤ)))

end Erdos361.Certificates.T6TripledWidths
