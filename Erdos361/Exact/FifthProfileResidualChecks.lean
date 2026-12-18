module

public import Erdos361.Certificates.LowBandsResidual.Band5Cells27

/-! # A uniform strict budget for the fifth-band residual cells -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual Certificates.BandsScalar

/-- The same rational budget applies to both top alternatives. -/
def fifthBudget : NQ := NQ.ofFrac 238095 10000000

/-- The terminal word uses the strict budget and the supplied cap on the other rows. -/
def fifthTerminal (c : Band5TerminalCell) (fixed : Bool) (w : Band5TerminalWord) (other : NQ) : Bool :=
  terminalWordOK fifthBudget other (band5FrozenRowCapThrough27 c fixed w.earlier)
    (band5FrozenRowCapThrough27 c fixed (Nat.sub c.rows 1)) c.hi c.width
    w.left w.right w.large w.small

/-- The two affine endpoint checks for each of the three terminal choices. -/
def fifthPair (fixed : Bool) (c : WordCell) : Bool :=
  let b := band5PairBranch fixed
  closesLE (top 5) fifthBudget b.cap b.strip (wordCoeff profile5Through27 b.cap c.cell c.word) c.cell

/-- The six short-prefix cells and the exceptional two-row cell
have separate physical arguments. All others use a strict budget. -/
def fifthCheck (fixed : Bool) (c : Band5Cell27) : Bool :=
  let x := c.cell
  match c.proof with
  | .plain => (band5FrozenRowSumThrough27 x fixed).le fifthBudget
  | .terminal w => fifthTerminal x fixed w (band5FrozenOtherSumThrough27 x fixed w.earlier) ||
      (!fixed && (NQ.ofFrac 19 252).le x.lo && x.hi.le (NQ.ofFrac 5 63))
  | .pair coeff small large tail choices words =>
    fifthPair fixed ⟨⟨x.lo, x.hi, x.rows, coeff, small, large, tail, choices⟩, words⟩
  | .pairs words => (band5WordCoverCap27 x fixed (List.range x.rows) words).le fifthBudget
  | .mixedTerminal w words =>
    fifthTerminal x fixed w (band5WordCoverCap27 x fixed (band5TerminalSlots27 x w) words)
  | .donor _ _ => ((NQ.ofFrac 5 84).le x.lo && x.hi.le (NQ.ofFrac 1 16)) ||
      ((NQ.ofFrac 5 63).le x.lo && x.hi.le (NQ.ofFrac 2 21))

end Erdos361.Reciprocal
