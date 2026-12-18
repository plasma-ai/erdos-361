module

public import Erdos361.Certificates.T4Generator.Families

/-! # Pure-word rows of the row 19 ledger runs

A pure-word row `z_j ≤ ρ` caps one window by `h` copies of itself, for even `h`. The checker
recognizes it from its unit coefficients, the strict budget `h (v - j l) < 1 + l` at the cutoff
`v` and least scale `l`, and a right side at least `u k / e` at the greatest scale `u` for every
rank `k` that the half-word cap allows at an order `e ∤ 420`. Orders below `201` are checked one
by one; above, the rank bound `k ≤ 1 + (e - 3) / h` gives at most `(h + 198) / (201 h)`. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The largest quotient rank of `h` copies of one window at order `e` that omits an even
target: `1 + (e - 2 - f) / h`, with the fixed-point correction `f = 1` at odd `e` and `f = 2`
at even `e`. -/
def pureRankCap (h e : ℕ) : ℕ := 1 + (e - 2 - (if e % 2 = 1 then 1 else 2)) / h

/-- A pure-word row `z_j ≤ rhs` for `h` copies, with `h` even and at least `4`, a strict budget
at the cutoff `v` and least scale `l`, and a right side that covers every allowed rank at the
greatest scale `u`. -/
def pureRowOK (cutoff lo hi : NQ) (size : ℕ) (b : BaseRow) : Bool :=
  match b.params with
  | [j, h] => Nat.blt j size && unitDiffOK size b.row j none && h % 2 == 0 && Nat.ble 4 h &&
      NQ.lt (NQ.nsmul h (NQ.tsub cutoff (NQ.nsmul j lo))) (NQ.add (NQ.ofNat 1) lo) &&
      (List.range 201).all (fun e => e == 0 || 420 % e == 0 ||
        NQ.le (NQ.nsmul (pureRankCap h e) hi) (NQ.nsmul e b.row.rhs)) &&
      NQ.le (NQ.nsmul (h + 198) hi) (NQ.nsmul (201 * h) b.row.rhs)
  | _ => false

/-- Every pure-word base row of a run passes `pureRowOK`. -/
def pureOK (r : Run) : Bool :=
  r.cells.all fun c => c.base.all fun b =>
    !decide (b.family = .pure) || pureRowOK r.cutoff c.lo c.hi c.size b

/-- **The ledger pure-word rows.** Every pure-word base row of the ledger runs passes. -/
theorem ledgerRuns_pureOK : ledgerRuns.all pureOK = true := by decide +kernel

end Erdos361.Certificates.T4Generator
