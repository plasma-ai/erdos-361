module

public import Erdos361.Certificates.T4Generator.Families

/-! # Checker for the early-top rows of the row 19 ledger runs

The early-top row `z_0 ≤ u/4` rests on the saturated fourfold top bound. If the
top window carries more than a quarter of its scale, its quotient has an order `e ≡ 3 mod 4`
whose top support has `m = (e + 1)/4` labels and whose doubled support has `(e - 1)/2`. The
phase labels below a cutoff `t` then obey two word bounds: `h` copies with `h t ≤ τ`, where
`τ = 1 - 2 s + 3 l/2`, land in `k = (e + 1)/2` allowed labels, and `j` copies with `j t ≤ s`
land in the top support. With a stabilizer of size `d`, whose index does not divide the target
class `b`, Kneser bounds the label count by `d (1 + (⌊K/d⌋ - 1)/h)` for a containing rank `K`.

The checker takes the cutoff range `[l, s]` in pieces with fixed arities, given as data, and
confirms that the integrated label rate is at most the benchmark for every order `e < 200` and
target class `b`, and for the large orders, where `m/e ≤ 201/800` and quotient orders `q ≥ 51`
use the bound `r/h + (1 - 1/h)/51`. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- A piece `[lo, hi]` of the cutoff range with the arities of the long and short words. -/
structure TopPiece where
  /-- The left end. -/
  lo : NQ
  /-- The right end. -/
  hi : NQ
  /-- The arity `h` of the word into the allowed labels. -/
  long : ℕ
  /-- The arity `j` of the word into the top support. -/
  short : ℕ

/-- The early-top pieces of a cell at one cutoff, least scale and benchmark. -/
structure TopEntry where
  /-- The cutoff `s`. -/
  cutoff : NQ
  /-- The least scale `l`. -/
  lo : NQ
  /-- The benchmark `B`. -/
  bench : NQ
  /-- The pieces, from `l` to `s`. -/
  pieces : List TopPiece

/-- The pieces start at `reach`, are contiguous and reach `s`, with positive arities,
`h r + 2 s ≤ 1 + 3 l/2` and `j r ≤ s` at each right end `r`. -/
def topChainOK (s lo : NQ) : NQ → List TopPiece → Bool
  | reach, [] => NQ.le s reach
  | reach, p :: ps => NQ.le p.lo reach && NQ.le reach p.lo && NQ.lt p.lo p.hi &&
      Nat.blt 0 p.long && Nat.blt 0 p.short &&
      NQ.le (NQ.add (NQ.nsmul p.long p.hi) (NQ.nsmul 2 s))
        (NQ.add (NQ.ofNat 1) (NQ.divNat (NQ.nsmul 3 lo) 2)) &&
      NQ.le (NQ.nsmul p.short p.hi) s && topChainOK s lo p.hi ps

/-- The Kneser cap `max d (1 + (⌊r/d⌋ - 1)/h)` over the admissible stabilizer sizes `d ≤ r`. -/
def topCap (ds : List ℕ) (r h : ℕ) : ℕ :=
  ds.foldl (fun acc d => if Nat.ble d r then Nat.max acc (d * (1 + (r / d - 1) / h)) else acc) 0

/-- The label count of a piece at order `e`: at most the top rank, and at most both word caps. -/
def topRate (e : ℕ) (ds : List ℕ) (p : TopPiece) : ℕ :=
  Nat.min ((e + 1) / 4) (Nat.min (topCap ds ((e + 1) / 2) p.long) (topCap ds ((e + 1) / 4) p.short))

/-- The integral of the piecewise label rate `f` over the pieces. -/
def topIntegral (f : TopPiece → NQ) : List TopPiece → NQ
  | [] => NQ.ofNat 0
  | p :: ps => NQ.add (NQ.mul (NQ.tsub p.hi p.lo) (f p)) (topIntegral f ps)

/-- The stabilizer sizes at order `e` and target class `b`: proper divisors `d` whose index
`e/d` does not divide `b`. -/
def topDivisors (e b : ℕ) : List ℕ :=
  (List.range e).filter fun d => d != 0 && e % d == 0 && b % (e / d) != 0

/-- Every target class `b` at order `e`, a proper divisor of `e` divisible by `gcd e 420`,
integrates to at most `B`. -/
def topOrderOK (B : NQ) (ps : List TopPiece) (e : ℕ) : Bool :=
  (List.range e).all fun b => b == 0 || e % b != 0 || b % Nat.gcd e 420 != 0 ||
    NQ.le (topIntegral (fun p => ⟨topRate e (topDivisors e b) p, e - 1⟩) ps) B

/-- The large-order cap: `r/h + (1 - 1/h)/51` for quotient orders from `51`, and the rounded
caps `(1 + (⌊r q⌋ - 1)/h)/q` at the odd quotient orders `9 ≤ q < 51` with `q ∤ 420`. -/
def topLargeCap (r : NQ) (h : ℕ) : NQ :=
  (List.range 51).foldl (fun acc q =>
      if q % 2 == 1 && Nat.ble 9 q && 420 % q != 0 then
        NQ.max acc ⟨1 + (NQ.floorNat (NQ.nsmul q r) - 1) / h, q - 1⟩
      else acc)
    (NQ.add (NQ.divNat r h) ⟨h - 1, 51 * h - 1⟩)

/-- The normalized label rate of a piece at the orders from `200`. -/
def topLargeRate (p : TopPiece) : NQ :=
  NQ.min ⟨201, 799⟩ (NQ.min (topLargeCap ⟨201, 399⟩ p.long) (topLargeCap ⟨201, 799⟩ p.short))

/-- The saturated top bound at the cutoff `s`, least scale `l` and benchmark `B`, for given
pieces: a valid chain, a budgeted fourfold top `4 s < 1 + l`, and every order integrating to at
most `B`. -/
def topSaturatedOK (s lo B : NQ) (ps : List TopPiece) : Bool :=
  NQ.lt (NQ.nsmul 4 s) (NQ.add (NQ.ofNat 1) lo) && topChainOK s lo lo ps &&
    (List.range 200).all (fun e => e % 4 != 3 || Nat.blt e 11 || topOrderOK B ps e) &&
    NQ.le (topIntegral topLargeRate ps) B

/-- An entry passes `topSaturatedOK` at its own cutoff, least scale and benchmark. -/
def topEntryOK (t : TopEntry) : Bool := topSaturatedOK t.cutoff t.lo t.bench t.pieces

/-- An early-top row is the unit row `z_0 ≤ rhs` with `rhs ≥ u/4`, in a cell with an entry at
its cutoff and least scale whose benchmark is at most the run's. -/
def earlyTopRowOK (entries : List TopEntry) (cutoff B lo hi : NQ) (size : ℕ) (b : BaseRow) :
    Bool :=
  Nat.blt 0 size && unitDiffOK size b.row 0 none && NQ.le (NQ.divNat hi 4) b.row.rhs &&
    entries.any fun t => NQ.le t.cutoff cutoff && NQ.le cutoff t.cutoff && NQ.le t.lo lo &&
      NQ.le lo t.lo && NQ.le t.bench B

/-- Every early-top base row of a run passes `earlyTopRowOK`. -/
def earlyTopOK (entries : List TopEntry) (r : Run) : Bool :=
  r.cells.all fun c => c.base.all fun b =>
    !decide (b.family = .earlyTop) ||
      earlyTopRowOK entries r.cutoff r.benchmark c.lo c.hi c.size b

end Erdos361.Certificates.T4Generator
