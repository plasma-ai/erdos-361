module

public import Erdos361.Certificates.Row0SmallCells.Rows
public import Erdos361.Certificates.SmallScale.Checker

/-!
# Kernel checker for the small-scale cells from `1/250`

A `Cell` is one closed cell `[l, r]` of the certificate: its endpoints as fractions, its number
of bins, and named rows, each with a positive multiplier `a / scale` and a claimed upper bound
`β / unit` for its right side. `checkCell` tests that every row is admissible, recomputes each
right side from the row's name and tests that it is at most the claimed bound, and tests that
every bin receives load at least one and that the claimed bounds cost at most `B`.

A right side is a maximum over the counted quotient orders. A `CapEntry` lists, for one
choice of slot multiplicities, inclusion count, floor and choice of skipped physical orders, the
ranks at the orders with a conductor bound (zero at the orders not counted) and an upper bound
for the normalized ranks at the other counted orders. `entryOK` recomputes an entry;
`checkCell` only looks entries up, so each rank is computed once for all cells. The fees and the conductor tests are those of
`SmallScale.Kernel`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0SmallCells

/-- The ranks of words with `h` and `k` slots, inclusion count `inclusion` (capped at `k`) and
order floor `lower`. -/
structure CapEntry where
  /-- The slots of the long prefix. -/
  h : ℕ
  /-- The slots of the short prefix. -/
  k : ℕ
  /-- The inclusion count, at most `k`. -/
  inclusion : ℕ
  /-- The order floor. -/
  lower : ℕ
  /-- Whether the physical orders are left out. -/
  skip : Bool
  /-- An upper bound for the normalized ranks at the counted orders without a conductor
  bound. -/
  best : NQ
  /-- The ranks at the orders of `conductorTable`, in its order, and zero at the orders not
  counted. -/
  ranks : List ℕ

/-- One closed cell of the certificate. -/
structure Cell where
  /-- The left endpoint, as numerator and denominator. -/
  lo : ℕ × ℕ
  /-- The right endpoint, as numerator and denominator. -/
  hi : ℕ × ℕ
  /-- The number of bins `⌈S/l⌉ - 1`. -/
  bins : ℕ
  /-- The common denominator of the multipliers. -/
  scale : ℕ
  /-- The common denominator of the claimed bounds. -/
  unit : ℕ
  /-- The rows, each with the numerators of its multiplier and of its claimed bound. -/
  rows : List (Row × ℕ × ℕ)

namespace Cell

/-- The left endpoint of a cell. -/
def left (c : Cell) : ℚ := c.lo.1 / c.lo.2

/-- The right endpoint of a cell. -/
def right (c : Cell) : ℚ := c.hi.1 / c.hi.2

end Cell

namespace Kernel

/-- The entry of a table for `h` and `k` slots, inclusion count `I`, floor `lower` and
`skip`. -/
def find (h k I lower : ℕ) (skip : Bool) : List CapEntry → Option CapEntry
  | [] => none
  | x :: xs =>
    cond (Nat.beq x.h h && Nat.beq x.k k && Nat.beq x.inclusion I && Nat.beq x.lower lower &&
      x.skip == skip) (some x) (find h k I lower skip xs)

/-- `wordCap lower skip u v y h k I ≤ T`, from the table entry of `h`, `k`, `min I k`,
`lower` and `skip`. -/
def capLE (table : List CapEntry) (u v y : NQ) (h k I lower : ℕ) (skip : Bool) (T : NQ) :
    Bool :=
  match find h k (min I k) lower skip table with
  | some x =>
    NQ.le ⟨Nat.add 142 (Nat.add h k), 143⟩ T && NQ.le x.best T &&
      SmallScale.Kernel.conductorsLE u v y h k T SmallScale.Kernel.conductorTable x.ranks
  | none => false

/-- `FloorOK`, decided. -/
def floorOK (p i h lower : ℕ) : Bool :=
  Nat.beq lower 8 || (Nat.beq lower 64 && Nat.beq i 0 && Nat.ble 4 h && Nat.ble p 4)

/-- `Row.Admissible`, decided. -/
def admissible (l : NQ) (N : ℕ) : Row → Bool
  | .site i => Nat.blt i N
  | .mono i => Nat.blt (Nat.succ i) N
  | .pure p i h lower =>
    Nat.ble 1 p && Nat.blt i N && Nat.ble 2 h &&
      NQ.lt (NQ.nsmul h (SmallScale.Kernel.height l i))
        (NQ.add SmallScale.Kernel.one (NQ.nsmul p l)) && floorOK p i h lower
  | .phys p i =>
    Nat.ble 1 p && Nat.blt i N &&
      NQ.lt (NQ.nsmul 8 (SmallScale.Kernel.height l i))
        (NQ.add SmallScale.Kernel.one (NQ.nsmul p l))
  | .pair p i j h k lower =>
    Nat.ble 1 p && Nat.blt i j && Nat.blt j N && Nat.ble 1 h && Nat.ble 1 k &&
      NQ.lt (NQ.add (NQ.nsmul h (SmallScale.Kernel.height l i))
        (NQ.nsmul k (SmallScale.Kernel.height l j)))
        (NQ.add SmallScale.Kernel.one (NQ.nsmul p l)) && floorOK p i h lower

/-- `row.bound l r ≤ b`. -/
def boundLE (table : List CapEntry) (l r b : NQ) : Row → Bool
  | .site i =>
    NQ.le r b || NQ.le (NQ.tsub SmallScale.Kernel.anchor (NQ.nsmul (Nat.succ i) l)) b
  | .mono _ => true
  | .pure p i h lower =>
    capLE table (SmallScale.Kernel.height l i) SmallScale.Kernel.zero (NQ.nsmul p l) h 0 0 lower
      false (NQ.div (NQ.nsmul h b) (NQ.nsmul p r))
  | .phys p i =>
    let u := SmallScale.Kernel.height l i
    let y := NQ.nsmul p r
    capLE table u SmallScale.Kernel.zero (NQ.nsmul p l) 8 0 0 8 true (NQ.div (NQ.nsmul 8 b) y) &&
      physOrders.all fun x =>
        NQ.le (NQ.divNat (NQ.nsmul (2 * x.2 - 1) y) (2 * x.1)) b &&
          NQ.le (NQ.divNat (NQ.tsub (NQ.add u (NQ.nsmul (x.2 - 1) y)) (NQ.ofFrac 1 9)) x.1) b
  | .pair p i j h k lower =>
    capLE table (SmallScale.Kernel.height l i) (SmallScale.Kernel.height l j) (NQ.nsmul p l) h k
      (SmallScale.Kernel.inclusion l r i j) lower false (NQ.div b (NQ.nsmul p r))

/-- Bin `t` lies in the window of `p` bins from `i`. -/
def inWindow (i p t : ℕ) : Bool := Nat.ble i t && Nat.blt t (Nat.add i p)

/-- The positive part of `Row.coeff`. -/
def posCoeff : Row → ℕ → ℕ
  | .site i, t => cond (Nat.beq t i) 1 0
  | .mono i, t => cond (Nat.beq t (Nat.succ i)) 1 0
  | .pure p i _ _, t => cond (inWindow i p t) 1 0
  | .phys p i, t => cond (inWindow i p t) 1 0
  | .pair p i j h k _, t => Nat.add (cond (inWindow i p t) h 0) (cond (inWindow j p t) k 0)

/-- The negative part of `Row.coeff`. -/
def negCoeff : Row → ℕ → ℕ
  | .mono i, t => cond (Nat.beq t i) 1 0
  | _, _ => 0

/-- The positive load of bin `t`, scaled by the common denominator. -/
def posLoad (t : ℕ) : List (Row × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.1 (posCoeff p.1 t)) (posLoad t ps)

/-- The negative load of bin `t`, scaled by the common denominator. -/
def negLoad (t : ℕ) : List (Row × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.1 (negCoeff p.1 t)) (negLoad t ps)

/-- Every bin below `n` receives load at least `scale`. -/
def loadsOK (rows : List (Row × ℕ × ℕ)) (scale : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => Nat.ble (Nat.add scale (negLoad t rows)) (posLoad t rows) && loadsOK rows scale t

/-- The total of the claimed bounds, scaled by both common denominators. -/
def cost : List (Row × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.1 p.2.2) (cost ps)

end Kernel

/-- An entry of the rank table is correct: its ranks are those of `wordRank` at the counted
orders and zero at the others, and `best` bounds the normalized ranks at the other counted
orders. -/
def entryOK (x : CapEntry) : Bool :=
  SmallScale.orders.all (fun e => (SmallScale.Kernel.conductor e).isSome ||
    !counted x.lower x.skip e ||
    NQ.le (NQ.divNat (NQ.ofNat (wordRank e x.h x.k x.inclusion)) e) x.best) &&
    decide (x.ranks = SmallScale.Kernel.conductorTable.map
      (fun p => if counted x.lower x.skip p.1 then wordRank p.1 x.h x.k x.inclusion else 0))

/-- The test of one cell: valid endpoints and bin count, positive admissible multipliers, right
sides at most their claimed bounds, load at least one on every bin, and claimed cost at most
`B`. -/
def checkCell (table : List CapEntry) (c : Cell) : Bool :=
  let l := NQ.ofFrac c.lo.1 c.lo.2
  let r := NQ.ofFrac c.hi.1 c.hi.2
  Nat.blt 0 c.lo.1 && Nat.blt 0 c.lo.2 && Nat.blt 0 c.hi.2 && Nat.blt 0 c.scale &&
    Nat.blt 0 c.unit && NQ.lt l r &&
    NQ.le SmallScale.Kernel.anchor (NQ.nsmul (Nat.succ c.bins) l) &&
    NQ.lt (NQ.nsmul c.bins l) SmallScale.Kernel.anchor &&
    NQ.le (NQ.nsmul (Nat.sub c.bins 1) r) SmallScale.Kernel.anchor &&
    c.rows.all (fun p => Nat.blt 0 p.2.1 && Kernel.admissible l c.bins p.1 &&
      Kernel.boundLE table l r (NQ.ofFrac p.2.2 c.unit) p.1) &&
    Kernel.loadsOK c.rows c.scale c.bins &&
    Nat.ble (Nat.mul 30 (Kernel.cost c.rows)) (Nat.mul c.scale c.unit)

/-- The cells `cs` tile the interval from `start` to `finish`, both given as numerator and
denominator: the first cell begins at `start`, each later cell begins where the one before it
ends, and the last cell ends at `finish`. -/
def chainOK (start : ℕ × ℕ) (cs : List Cell) (finish : ℕ × ℕ) : Bool :=
  match cs with
  | [] => false
  | c :: rest =>
    Nat.beq c.lo.1 start.1 && Nat.beq c.lo.2 start.2 &&
      match rest with
      | [] => Nat.beq c.hi.1 finish.1 && Nat.beq c.hi.2 finish.2
      | _ :: _ => chainOK c.hi rest finish

end Erdos361.Certificates.Row0SmallCells
