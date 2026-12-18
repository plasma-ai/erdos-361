module

public import Erdos361.Certificates.Kernel

/-! # Kernel checker for the affine scalar-band cells -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- A cap bounds a mass by a sum of a multiple of the spacing and a multiple of the strip. -/
abbrev Cap := NQ × NQ

/-- Two positions in a list of terminal caps and the weight on the first one. -/
structure Selection where
  /-- The position of the first cap. -/
  first : ℕ
  /-- The position of the second cap. -/
  second : ℕ
  /-- The weight on the first cap. -/
  weight : NQ

/-- The frozen coefficient bounds and the three terminal choices for a cell. -/
structure Cell where
  /-- The left endpoint. -/
  lo : NQ
  /-- The right endpoint. -/
  hi : NQ
  /-- The number of sample rows. -/
  rows : ℕ
  /-- The sum of the nonterminal densities. -/
  coeff : NQ
  /-- The numerator of the small-index terminal density before the half condition. -/
  small : NQ
  /-- The large-index terminal density. -/
  large : NQ
  /-- The diverging-index terminal density. -/
  tail : NQ
  /-- One convex combination for each of the three alternatives. -/
  choices : List Selection

/-- One list of caps for each of the terminal index alternatives. -/
def terminalCaps (cap strip small large tail : NQ) : List (List Cap) :=
  let z := NQ.ofNat 0
  let common := [(z, NQ.ofNat 1), (z, strip), (cap, z)]
  [common ++ [(small.divNat 2, z), (z, small)], common ++ [(z, large)], common ++ [(tail, z)]]

/-- Combine two caps with weights that sum to one. -/
def mixCaps (p q : Cap) (z : NQ) : Cap :=
  let other := (NQ.ofNat 1).tsub z
  ((z.mul p.1).add (other.mul q.1), (z.mul p.2).add (other.mul q.2))

/-- The score at an endpoint of a cell using the combined terminal bound. -/
def endpointScore (top coeff a : NQ) (rows : ℕ) (p : Cap) : NQ :=
  (a.mul (coeff.add p.1)).add ((top.tsub (NQ.nsmul rows a)).mul p.2)

/-- Check the weight and strict upper bounds at both endpoints. -/
def selectionOK (top base : NQ) (c : Cell) (caps : List Cap) (s : Selection) : Bool :=
  match caps[s.first]?, caps[s.second]? with
  | some p, some q =>
    let bound := mixCaps p q s.weight
    s.weight.le (NQ.ofNat 1) && (endpointScore top c.coeff c.lo c.rows bound).lt base &&
      (endpointScore top c.coeff c.hi c.rows bound).lt base
  | _, _ => false

/-- Check the row-count interval and the three terminal alternatives. -/
def cellOK (top base cap strip : NQ) (c : Cell) : Bool :=
  Nat.blt 0 c.rows && c.lo.lt c.hi && (top.divNat (c.rows + 1)).le c.lo &&
    (NQ.nsmul c.rows c.hi).le top &&
    match c.choices, terminalCaps cap strip c.small c.large c.tail with
    | [p, q, r], [xs, ys, zs] =>
      selectionOK top base c xs p && selectionOK top base c ys q && selectionOK top base c zs r
    | _, _ => false

/-- Check a consecutive chain of closed cells starting at the endpoint of the staircase. -/
def chainOK (top base cap strip trim : NQ) : NQ → List Cell → Bool
  | edge, [] => trim.le edge
  | edge, c :: cs => edge.le c.lo && c.lo.le edge && cellOK top base cap strip c &&
    chainOK top base cap strip trim c.hi cs

/-- The arithmetic data for one scalar top-index alternative. -/
structure Branch where
  /-- The top density cap. -/
  cap : NQ
  /-- The top terminal strip factor. -/
  strip : NQ
  /-- The maximum scale to cover. -/
  trim : NQ
  /-- The largest scale covered by the staircase estimate. -/
  start : NQ
  /-- The integral of the staircase. -/
  integral : NQ
  /-- The total size of the staircase jumps. -/
  variation : NQ
  /-- The chain above the staircase part. -/
  cells : List Cell

/-- The base value at the join. -/
def baseline (k : ℕ) : NQ := NQ.ofFrac 1 (Nat.mul (Nat.add k 1) (Nat.add k 2))

/-- The cutoff at the join. -/
def top (k : ℕ) : NQ := NQ.nsmul (Nat.add k 3) (baseline k)

/-- Check the affine staircase estimate and the chain of cells above its endpoint. -/
def branchOK (k : ℕ) (b : Branch) : Bool :=
  (NQ.ofNat 0).lt b.start && (b.integral.add (b.start.mul b.variation)).lt (baseline k) &&
    chainOK (top k) (baseline k) b.cap b.strip b.trim b.start b.cells

end Erdos361.Certificates.BandsScalar
