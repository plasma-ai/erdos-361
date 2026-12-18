module

public import Erdos361.Certificates.T4Generator.EarlyTop
public import Erdos361.Certificates.T4Generator.HighRate

/-! # Block rows of the row 19 ledger runs

A block row caps the total of `w` consecutive windows from index `i`. In the ledger runs
every block row is either a quarter row `z_0 ≤ u/4`, recognized as an early-top row with an
entry of its own, or a high-rate row at `h = 5` copies and the rate `2/9`, or at `h = 6` copies
and the rate `2/11`. A high-rate row needs a right side at least `w u p/d`, the budget
`h (v - i l) ≤ 1 + w l`, and a checked tuple at the run's cutoff whose benchmark is at most the
run's, whose window cutoff is at least `v - i l` and whose length is at most `w l`. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The row has coefficient one on the windows `i, …, i + w - 1` and zero elsewhere. -/
def blockCoeffOK (size : ℕ) (r : Row) (i w : ℕ) : Bool :=
  (List.range size).all fun q =>
    r.pos.getD q 0 == (if i ≤ q ∧ q < i + w then 1 else 0) && r.neg.getD q 0 == 0

/-- A high-rate row of `w` windows from index `i` with right side `rhs`, at `h` copies and the
rate `p/d`, in a cell `[l, u]` of a run with cutoff `v` and benchmark `B`. -/
def highRateOK (h p d : ℕ) (tuples : List HighTuple) (cutoff B lo hi : NQ) (w i : ℕ)
    (rhs : NQ) : Bool :=
  NQ.le (NQ.mul ⟨p, d - 1⟩ (NQ.nsmul w hi)) rhs &&
    NQ.le (NQ.nsmul h (NQ.tsub cutoff (NQ.nsmul i lo))) (NQ.add (NQ.ofNat 1) (NQ.nsmul w lo)) &&
    tuples.any fun tp => NQ.le tp.cutoff cutoff && NQ.le cutoff tp.cutoff && NQ.le tp.bench B &&
      NQ.le (NQ.tsub cutoff (NQ.nsmul i lo)) tp.top && NQ.le tp.scale (NQ.nsmul w lo)

/-- A block row is a quarter row with an entry, or a high-rate row at five or six copies. -/
def blockRowOK (quarter : List TopEntry) (t5 t6 : List HighTuple) (cutoff B lo hi : NQ)
    (size : ℕ) (b : BaseRow) : Bool :=
  earlyTopRowOK quarter cutoff B lo hi size b ||
    match b.params with
    | [w, i] => Nat.blt 0 w && Nat.ble (i + w) size && blockCoeffOK size b.row i w &&
        (highRateOK 5 2 9 t5 cutoff B lo hi w i b.row.rhs ||
          highRateOK 6 2 11 t6 cutoff B lo hi w i b.row.rhs)
    | _ => false

/-- Every block base row of a run passes `blockRowOK`. -/
def blockOK (quarter : List TopEntry) (t5 t6 : List HighTuple) (r : Run) : Bool :=
  r.cells.all fun c => c.base.all fun b =>
    !decide (b.family = .block) || blockRowOK quarter t5 t6 r.cutoff r.benchmark c.lo c.hi c.size b

end Erdos361.Certificates.T4Generator
