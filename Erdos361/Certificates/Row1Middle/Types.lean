module

public import Erdos361.Certificates.MovingCells.Checker
public import Erdos361.Certificates.Row1Middle.Fourth
public import Erdos361.Certificates.Row1Middle.SharpPower
public import Erdos361.Certificates.Row1Middle.PureRank
public import Erdos361.Certificates.T4Generator.PrefixCap
public import Erdos361.Certificates.T4Generator.HighRateCases5
public import Erdos361.Certificates.T4Generator.HighRateCases6

/-! # Selected dual rows for the middle scales of Row 1 -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

open MovingCells

/-- Natural-number fraction literals in the Row 1 middle certificate data. -/
scoped instance : HDiv ℕ ℕ NQ where
  hDiv := NQ.ofFrac

/-- Rational strip endpoints for a saturated half-pair tail score. -/
structure SatBands where
  first : NQ
  firstThirteen : NQ
  half : NQ
  third : NQ

/-- The physical comparison used to justify a selected inequality. -/
inductive Kind where
  | sharpPower5 (period index : ℕ)
  | highPower5 (period index : ℕ)
  | highPower6 (period index : ℕ)
  | movingHalf (period first second : ℕ)
  | order (first second : ℕ)
  | ordinaryFourth (period index : ℕ)
  | physicalPure (power : ℕ)
  | prefix (index : ℕ)
  | quarter (period first second : ℕ)
  | saturatedDouble (period first second : ℕ) (bands : SatBands)
  | saturatedFourth (period index : ℕ) (bands : SatBands)
  | slot (index : ℕ)
  | strongerFourth (p q period index : ℕ)
  | strongerHalf
  | word

/-- Each row carries its physical comparison and the algebraic dual data. -/
structure SelectedRow where
  kind : Kind
  pos : List ℕ
  neg : List ℕ
  weight : NQ
  cost : NQ

/-- A selected row has the same cost at each corner. -/
def SelectedRow.row (r : SelectedRow) : Row :=
  let c := SQ.ofNQ r.cost
  ⟨r.pos, r.neg, r.weight, c, c, c, c⟩

/-- One row with a constant cost across a scale cell. -/
def selectedRow (kind : Kind) (pos neg : List ℕ) (weight cost : NQ) : SelectedRow :=
  ⟨kind, pos, neg, weight, cost⟩

/-- One scale cell with its selected physical comparisons. -/
structure ScaleCell where
  lo : NQ
  hi : NQ
  bins : ℕ
  rows : List SelectedRow

/-- The corresponding fixed-cutoff dual cell. -/
def ScaleCell.cell (c : ScaleCell) : Cell :=
  ⟨79 / 280, 79 / 280, c.lo, c.hi, SQ.ofNat 0, SQ.ofNQ (1 / 20),
    c.bins, c.rows.map SelectedRow.row⟩

/-- The lower pair budget and the most that rounding and trimming can cost on a cell. -/
def pairCost (c : ScaleCell) (m k i j : ℕ) (rate : NQ) : NQ :=
  let period := NQ.nsmul k c.lo
  let total := NQ.tsub (79 / 140) (NQ.nsmul (i + j) c.lo)
  let budget := NQ.divNat (NQ.add (NQ.ofNat 1) period) m
  NQ.add (NQ.mul rate (NQ.nsmul k c.hi)) (NQ.tsub total budget)

def pairOK (c : ScaleCell) (r : SelectedRow) (m k i j : ℕ) (rate : NQ) : Bool :=
  decide (0 < k ∧ i ≤ j ∧ j < c.bins ∧
    r.pos = ((List.range k).map (i + ·) ++ (List.range k).map (j + ·)) ∧ r.neg = []) &&
  NQ.le (NQ.nsmul c.bins c.hi) (79 / 280) &&
  NQ.le (pairCost c m k i j rate) r.cost

/-- The Lev checker uses dense coefficient lists rather than lists of repeated indices. -/
def prefixBase (c : ScaleCell) (r : SelectedRow) (i : ℕ) : T4Generator.BaseRow :=
  ⟨.prefixCap, [i], ⟨(List.range c.bins).map r.pos.count,
    (List.range c.bins).map r.neg.count, r.cost⟩⟩

/-- Two copies of a pure block compare at the doubled-pair rate. -/
def SelectedRow.doubled (r : SelectedRow) : SelectedRow :=
  ⟨r.kind, r.pos ++ r.pos, r.neg ++ r.neg, r.weight, NQ.nsmul 2 r.cost⟩

/-- The residual budget after twice the window word is omitted. -/
def saturatedBudget (c : ScaleCell) (k i j : ℕ) : NQ :=
  let period := NQ.nsmul k c.lo
  let total := NQ.tsub (79 / 140) (NQ.nsmul (i + j) c.lo)
  let budget := NQ.divNat (NQ.add (NQ.ofNat 1) period) 2
  NQ.tsub (NQ.add (NQ.ofNat 1) (NQ.mul (3 / 2) period)) (NQ.min total budget)

def satScoreThirteen (lo : NQ) (b : SatBands) : NQ :=
  NQ.add (NQ.add (NQ.tsub b.firstThirteen lo) (NQ.nsmul 2 (NQ.tsub b.half b.firstThirteen)))
    (NQ.add (NQ.nsmul 3 (NQ.tsub b.third b.half)) (NQ.nsmul 4 (NQ.tsub (79 / 280) b.third)))

def satScoreLarge (lo : NQ) (b : SatBands) : NQ :=
  NQ.add (NQ.divNat (NQ.add (NQ.tsub b.first lo) (NQ.nsmul 2 (NQ.tsub b.half b.first))) 17)
    (NQ.add (NQ.mul (3 / 13) (NQ.tsub b.third b.half)) (NQ.divNat (NQ.tsub (79 / 280) b.third) 3))

def satBandsOK (lo ell : NQ) (b : SatBands) : Bool :=
  NQ.le (27 / 1000) lo && NQ.le (9 / 16) ell && NQ.le ell (NQ.ofNat 1) &&
  NQ.lt lo b.first && NQ.lt lo b.firstThirteen &&
  NQ.le b.first b.half && NQ.le b.firstThirteen b.half && NQ.le b.half b.third &&
  NQ.le b.third (79 / 280) &&
  NQ.lt (NQ.add (NQ.ofNat 1) (NQ.nsmul 2 b.first)) (NQ.nsmul 2 ell) &&
  (NQ.lt (NQ.add (NQ.ofNat 1) (NQ.nsmul 2 b.firstThirteen)) (NQ.nsmul 2 ell) ||
    NQ.lt (NQ.nsmul 7 b.firstThirteen) ell) &&
  NQ.lt (NQ.add (NQ.ofNat 1) b.half) (NQ.nsmul 2 ell) &&
  (NQ.lt (NQ.nsmul 3 b.third) ell || NQ.le b.third b.half) &&
  NQ.lt (79 / 140) ell && NQ.le (satScoreThirteen lo b) (13 / 20) &&
  NQ.le (satScoreLarge lo b) (1 / 20)

/-- The physical power bounds use an upper cutoff and lower period from a scale cell. -/
def highTuple (c : ScaleCell) (k i : ℕ) : T4Generator.HighTuple :=
  ⟨79 / 280, 1 / 20, NQ.tsub (79 / 280) (NQ.nsmul i c.lo), NQ.nsmul k c.lo⟩

def pureBlockShapeOK (c : ScaleCell) (r : SelectedRow) (h p d k i : ℕ) : Bool :=
  decide (0 < k ∧ i < c.bins ∧ r.pos = (List.range k).map (i + ·) ∧ r.neg = []) &&
  NQ.le (NQ.nsmul c.bins c.hi) (79 / 280) &&
  NQ.le (NQ.nsmul h (highTuple c k i).top) (NQ.add (NQ.ofNat 1) (highTuple c k i).scale) &&
  NQ.le (NQ.mul (NQ.ofFrac p d) (NQ.nsmul k c.hi)) r.cost

def highBlockOK (c : ScaleCell) (r : SelectedRow) (h d k i : ℕ)
    (cases : List (ℕ × ℕ × List T4Generator.HighSupport)) : Bool :=
  pureBlockShapeOK c r h 2 d k i && T4Generator.highTupleOK 2 d cases (highTuple c k i)

/-- The lone ordinary word repeats the second slot four times. -/
def SelectedRow.halfWord (r : SelectedRow) : SelectedRow :=
  ⟨r.kind, [1, 1], [], r.weight, NQ.divNat r.cost 2⟩

def rowWitnessOK (c : ScaleCell) (r : SelectedRow) : Bool :=
  match r.kind with
  | .physicalPure h =>
    pureBlockShapeOK c r h (pureNum h) (pureDen h) 1 3 &&
      decide ((h = 7 ∨ h = 8) ∧ pureLower h ≤ c.lo.val ∧ c.hi.val ≤ (59 / 1000 : ℚ))
  | .sharpPower5 k i =>
    pureBlockShapeOK c r 5 2 9 k i && sharpTupleOK 2 9 T4Generator.highCases5 (highTuple c k i)
  | .highPower5 k i => highBlockOK c r 5 9 k i T4Generator.highCases5
  | .highPower6 k i => highBlockOK c r 6 11 k i T4Generator.highCases6
  | .movingHalf k i j => pairOK c r 2 k i j (6 / 11)
  | .quarter k i j => pairOK c r 4 k i j (2 / 7)
  | .ordinaryFourth k i => pairOK c r.doubled 2 k i i (6 / 11)
  | .strongerFourth p q k i =>
    pureBlockShapeOK c r 4 p q k i && decide (0 < q ∧ (13 / 51 : ℚ) ≤ (p / q : ℚ)) &&
      fourthOrders.all (fourthOrderOK c.lo.val p q k i)
  | .strongerHalf =>
    decide (r.pos = [0, 2] ∧ r.neg = []) &&
      NQ.le (363 / 10000) c.lo && NQ.le c.hi (1 / 20) && NQ.le (NQ.mul (7 / 13) c.hi) r.cost
  | .saturatedDouble k i j b =>
    pairOK c r 2 k i j (1 / 2) && satBandsOK c.lo (saturatedBudget c k i j) b
  | .saturatedFourth k i b =>
    pairOK c r.doubled 2 k i i (1 / 2) && satBandsOK c.lo (saturatedBudget c k i i) b
  | .prefix i => T4Generator.prefixRowOK (79 / 280) c.lo c.hi c.bins (prefixBase c r i)
  | .word => decide (r.pos = [1, 1, 1, 1] ∧ r.neg = []) &&
    pairOK c r.halfWord 2 1 1 1 (6 / 11)
  | .slot i =>
    decide (i < c.bins ∧ r.pos = [i] ∧ r.neg = []) &&
    (NQ.le (NQ.mul (10 / 29) c.hi) r.cost ||
      NQ.le (NQ.tsub (79 / 280) (NQ.nsmul (i + 1) c.lo)) r.cost)
  | .order i j =>
    decide (i ≤ j ∧ j < c.bins ∧ r.pos = [j] ∧ r.neg = [i])

end Erdos361.Certificates.Row1Middle
