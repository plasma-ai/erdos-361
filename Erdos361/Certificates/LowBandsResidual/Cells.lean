module

public import Erdos361.Certificates.BandsCoupled.Checker
public import Erdos361.Certificates.BandsScalar.Profile

/-! # Kernel checker for cells with mixed words

A cell of the scalar bands closes at the baseline, not strictly below it, and may replace the
frozen densities of two nonterminal rows by the pair bound of one mixed word. The word is
checked as in the coupled bands, with the scalar top as its projection bound. -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar
open Erdos361.Certificates.BandsCoupled (Word Spec allFrom mixedOrderOK mixedTailOK gq gridUp
  mixedBound)

/-- A cell of the scalar bands and an optional mixed word on two of its nonterminal rows. -/
structure WordCell where
  /-- The cell: endpoints, rows, frozen quantities and terminal choices. -/
  cell : Cell
  /-- At most one mixed word. -/
  word : List Word

/-- The clipped density of row `i` at the arity frozen at the left end `lo`. -/
def frozenDensity (p : Profile) (cap lo : NQ) (i : ℕ) : NQ :=
  clipped cap (p.atArity (frozenArity (top p.index) lo i))

/-- Check the weight and the bounds at both endpoints, with coefficient `coeff`. -/
def selectionLE (top base coeff : NQ) (c : Cell) (caps : List Cap) (s : Selection) : Bool :=
  match caps[s.first]?, caps[s.second]? with
  | some p, some q =>
    let bound := mixCaps p q s.weight
    s.weight.le (NQ.ofNat 1) && (endpointScore top coeff c.lo c.rows bound).le base &&
      (endpointScore top coeff c.hi c.rows bound).le base
  | _, _ => false

/-- Check the three terminal alternatives with coefficient `coeff`. -/
def closesLE (top base cap strip coeff : NQ) (c : Cell) : Bool :=
  match c.choices, terminalCaps cap strip c.small c.large c.tail with
  | [p, q, r], [xs, ys, zs] =>
    selectionLE top base coeff c xs p && selectionLE top base coeff c ys q &&
      selectionLE top base coeff c zs r
  | _, _ => false

/-- The coefficient of the nonterminal rows: the frozen sum, with the pair bound of the word
in place of its two rows. -/
def wordCoeff (p : Profile) (cap : NQ) (c : Cell) : List Word → NQ
  | [] => c.coeff
  | w :: _ => ((c.coeff.tsub (frozenDensity p cap c.lo w.first)).tsub
      (frozenDensity p cap c.lo w.second)).add (gq w.bound)

/-- A word on two nonterminal rows within the strict budget at `lo`, whose pair bound holds
at every own index below `mixedBound` and in the large-index alternative. -/
def wordLE (m J : ℕ) (p : Profile) (cap strip : NQ) (c : Cell) (w : Word) : Bool :=
  let t := top p.index
  let R₁ := gridUp (frozenDensity p cap c.lo w.first)
  let R₂ := gridUp (frozenDensity p cap c.lo w.second)
  Nat.blt w.first w.second && Nat.blt (Nat.succ w.second) c.rows && Nat.blt 0 w.r &&
    Nat.blt 0 w.u &&
    ((NQ.nsmul w.r (t.tsub (NQ.nsmul w.first c.lo))).add
      (NQ.nsmul w.u (t.tsub (NQ.nsmul w.second c.lo)))).lt ((NQ.ofNat 1).add c.lo) &&
    allFrom (mixedOrderOK m J (Spec.scalar cap strip) w R₁ R₂) (mixedBound - 2) 2 &&
    mixedTailOK w R₁ R₂

/-- Check the row count, the frozen quantities, the word and the closing bounds of a cell. -/
def wordCellOK (m J : ℕ) (p : Profile) (b : Branch) (c : WordCell) : Bool :=
  let t := top p.index
  Nat.blt 0 c.cell.rows && c.cell.lo.lt c.cell.hi && (t.divNat (c.cell.rows + 1)).le c.cell.lo &&
    (NQ.nsmul c.cell.rows c.cell.hi).le t && frozenOK p b c.cell &&
    (match c.word with
      | [] => true
      | w :: _ => wordLE m J p b.cap b.strip c.cell w) &&
    closesLE t (baseline p.index) b.cap b.strip (wordCoeff p b.cap c.cell c.word) c.cell

/-- Check a consecutive chain of cells from `edge` to the trim of the branch. -/
def wordChainOK (m J : ℕ) (p : Profile) (b : Branch) : NQ → List WordCell → Bool
  | edge, [] => b.trim.le edge
  | edge, c :: cs => edge.le c.cell.lo && c.cell.lo.le edge && wordCellOK m J p b c &&
    wordChainOK m J p b c.cell.hi cs

/-- Check the staircase of a branch without cells, and the chain of word cells above it. -/
def wordBranchOK (m J : ℕ) (p : Profile) (b : Branch) (cells : List WordCell) : Bool :=
  b.cells.isEmpty && (NQ.ofNat 0).lt b.start &&
    (b.integral.add (b.start.mul b.variation)).lt (baseline p.index) && traceOK p b &&
    wordChainOK m J p b b.start cells

end Erdos361.Certificates.LowBandsResidual
