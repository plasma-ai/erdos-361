module

public import Erdos361.Certificates.T4Generator.Ledgers

/-! # Base row families of the row 19 ledger runs

Every base row of the ledger runs is a nesting row, an elementary slot row, or a row of one of
four physical families. The checker recognizes the nesting and slot rows from their
coefficients and right sides. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The families whose rows rest on physical lemmas: the block caps, the pure-word and
prefix caps, and the saturated top row. -/
def physicalFamilies : List Family := [.block, .pure, .prefixCap, .earlyTop]

/-- The row has the coefficients of `z_i - z_j` on the first `size` windows, where `j = none`
drops the second term. -/
def unitDiffOK (size : ℕ) (r : Row) (i : ℕ) (j : Option ℕ) : Bool :=
  (List.range size).all fun q =>
    r.pos.getD q 0 == (if q = i then 1 else 0) && r.neg.getD q 0 == (if some q = j then 1 else 0)

/-- A nesting row `z_i - z_{i - 1} ≤ rhs` with `0 < i < size`. -/
def orderRowOK (size : ℕ) (b : BaseRow) : Bool :=
  match b.params with
  | [i] => Nat.blt 0 i && Nat.blt i size && unitDiffOK size b.row i (some (i - 1))
  | _ => false

/-- A slot row `z_i ≤ rhs` with `rhs ≥ v - (i + 1) l` at the cutoff `v` and least scale `l`. -/
def slotRowOK (cutoff lo : NQ) (size : ℕ) (b : BaseRow) : Bool :=
  match b.params with
  | [i] => Nat.blt i size && unitDiffOK size b.row i none &&
      NQ.le (NQ.tsub cutoff (NQ.nsmul (i + 1) lo)) b.row.rhs
  | _ => false

/-- A base row of a cell of a run is a recognized nesting or slot row, or a physical row. -/
def baseRowOK (r : Run) (c : Cell) (b : BaseRow) : Bool :=
  match b.family with
  | .order => orderRowOK c.size b
  | .slot => slotRowOK r.cutoff c.lo c.size b
  | f => decide (f ∈ physicalFamilies)

/-- Every cell of a run has a positive least scale, and every base row passes `baseRowOK`. -/
def elementaryOK (r : Run) : Bool :=
  r.cells.all fun c => NQ.lt (NQ.ofNat 0) c.lo && c.base.all (baseRowOK r c)

/-- **The ledger base rows.** Every cell of the ledger runs has a positive least scale, and every
base row is a recognized nesting or slot row or a physical row. -/
theorem ledgerRuns_elementaryOK : ledgerRuns.all elementaryOK = true := by decide +kernel

end Erdos361.Certificates.T4Generator
